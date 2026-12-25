#!/usr/bin/env python3
"""Anti-Goodhart Dual-TCB boundary auditor and 8/8 hard-negative self-test for ActionCert.

Enforces:
- 4-strata project-owned partition:
    Stratum 1 (Tier-1 SecuritySpec): lean/ActionCert/Spec/SecuritySpec.lean (<= 5.0% project LOC)
    Stratum 2 (Tier-2 Models):       lean/ActionCert/Syntax.lean, lean/ActionCert/Semantics.lean
    Stratum 3 (Disjoint Proofs):     remaining lean/**/*.lean (excluding Vendor/ and lean/neg/)
    Stratum 4 (Safe Host Code):      python/**/*.py, scripts/*.py
- Stratum 5 (Vendored Shared Proof Canon): lean/Vendor/ConstellationCoreSingle.lean
  STRICTLY EXCLUDED from both Tier-1 numerator and denominator.
- Primed-ident & char-literal-aware Lean scanner and zero-exemption Python `tokenize` scanner.
"""

from __future__ import annotations

import argparse
import io
import json
import re
import tempfile
import tokenize
from pathlib import Path
from typing import Any

TIER1_FILES = {"lean/ActionCert/Spec/SecuritySpec.lean"}
TIER2_FILES = {"lean/ActionCert/Syntax.lean", "lean/ActionCert/Semantics.lean"}
VENDOR_PREFIX = "lean/Vendor/"
EXCLUDED_DIRS = {
    ".git",
    ".lake",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "out",
    "tmp",
    "bin",
    "build",
}

LEAN_HOLE_RE = re.compile(r"\b(sorry|sorryAx|admit|native_decide)\b")
LEAN_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\n])|[^'\\\n])'")
PY_FORBIDDEN_CALLS = {"eval", "exec", "__import__"}
PY_FORBIDDEN_ATTRS = {("os", "system"), ("os", "popen"), ("pickle", "loads")}


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def strip_lean_comments(src: str) -> str:
    """Strip Lean line (--) and nested block (/- ... -/) comments preserving string/char literals."""
    out: list[str] = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "'" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            m = LEAN_CHAR_LIT_RE.match(src, i)
            if m:
                out.append(m.group(0))
                i = m.end()
            else:
                out.append(ch)
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean comments AND replace string/char literals with spaces for hole/theorem scanning."""
    code = strip_lean_comments(src)
    out: list[str] = []
    i, n, in_str = 0, len(code), False
    while i < n:
        ch = code[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
        elif ch == "'" and (i == 0 or not _is_lean_ident_char(code[i - 1])):
            m = LEAN_CHAR_LIT_RE.match(code, i)
            if m:
                out.append(" " * len(m.group(0)))
                i = m.end()
            else:
                out.append(ch)
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def count_nonblank_lines(text: str) -> int:
    return sum(1 for ln in text.splitlines() if ln.strip())


def scan_python_file(src: str) -> tuple[int, list[str]]:
    """Zero-exemption Python `tokenize` LOC counter & forbidden-call scanner."""
    code_lines: set[int] = set()
    hits: list[str] = []
    tokens = list(tokenize.generate_tokens(io.StringIO(src).readline))

    prev_sig_type: int | None = None
    for idx, tok in enumerate(tokens):
        ttype, tstr, (srow, _), (erow, _), _ = tok
        if ttype in (
            tokenize.NL,
            tokenize.NEWLINE,
            tokenize.INDENT,
            tokenize.DEDENT,
            tokenize.ENCODING,
            tokenize.ENDMARKER,
            tokenize.COMMENT,
        ):
            if ttype in (tokenize.NEWLINE, tokenize.INDENT, tokenize.DEDENT):
                prev_sig_type = ttype
            continue
        if ttype == tokenize.STRING:
            nxt_type = tokens[idx + 1].type if idx + 1 < len(tokens) else tokenize.ENDMARKER
            is_standalone_doc = prev_sig_type in (
                None,
                tokenize.NEWLINE,
                tokenize.INDENT,
                tokenize.DEDENT,
            ) and nxt_type in (tokenize.NEWLINE, tokenize.ENDMARKER, tokenize.COMMENT)
            if not is_standalone_doc:
                for r in range(srow, erow + 1):
                    code_lines.add(r)
            prev_sig_type = ttype
            continue

        for r in range(srow, erow + 1):
            code_lines.add(r)
        if ttype == tokenize.NAME:
            nxt_str = tokens[idx + 1].string if idx + 1 < len(tokens) else ""
            prev_str = tokens[idx - 1].string if idx > 0 else ""
            if tstr in PY_FORBIDDEN_CALLS and nxt_str == "(" and prev_str != ".":
                hits.append(f"L{srow}: forbidden call {tstr}()")
            if (
                idx + 2 < len(tokens)
                and tokens[idx + 1].string == "."
                and tokens[idx + 2].type == tokenize.NAME
                and (tstr, tokens[idx + 2].string) in PY_FORBIDDEN_ATTRS
            ):
                hits.append(f"L{srow}: forbidden attr {tstr}.{tokens[idx + 2].string}")
            if (
                tstr == "shell"
                and idx + 2 < len(tokens)
                and tokens[idx + 1].string == "="
                and tokens[idx + 2].string == "True"
            ):
                hits.append(f"L{srow}: forbidden subprocess shell=True")
        prev_sig_type = ttype
    return len(code_lines), hits


def _should_skip(rel_parts: tuple[str, ...]) -> bool:
    return any(p in EXCLUDED_DIRS for p in rel_parts)


def scan_trust_boundary(repo_root: Path, *, max_tier1_ratio: float = 0.05) -> dict[str, Any]:
    """Scan repo and produce Anti-Goodhart Dual-TCB report (4-strata owned + Stratum 5 vendor)."""
    repo = repo_root.resolve()
    tier1_loc = 0
    tier2_loc = 0
    proof_lean_loc = 0
    safe_host_loc = 0
    vendored_loc = 0
    lean_holes: list[dict[str, Any]] = []
    py_violations: list[dict[str, Any]] = []
    per_file: list[dict[str, Any]] = []

    for p in sorted(repo.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(repo)
        if _should_skip(rel.parts):
            continue
        rel_posix = rel.as_posix()
        if rel_posix.startswith("lean/neg/"):
            continue
        if p.suffix == ".lean":
            raw = p.read_text(encoding="utf-8")
            stripped_comments = strip_lean_comments(raw)
            loc = count_nonblank_lines(stripped_comments)
            stripped_all = strip_lean_comments_and_strings(raw)
            for lineno, ln in enumerate(stripped_all.splitlines(), 1):
                for m in LEAN_HOLE_RE.finditer(ln):
                    lean_holes.append({"file": rel_posix, "line": lineno, "token": m.group(1)})
            if rel_posix.startswith(VENDOR_PREFIX):
                stratum = "stratum5_vendored_canon"
                vendored_loc += loc
            elif rel_posix in TIER1_FILES:
                stratum = "stratum1_tier1_spec"
                tier1_loc += loc
            elif rel_posix in TIER2_FILES:
                stratum = "stratum2_tier2_model"
                tier2_loc += loc
            else:
                stratum = "stratum3_disjoint_proofs"
                proof_lean_loc += loc
            per_file.append({"file": rel_posix, "stratum": stratum, "code_loc": loc})
        elif p.suffix == ".py":
            raw = p.read_text(encoding="utf-8")
            loc, hits = scan_python_file(raw)
            for h in hits:
                py_violations.append({"file": rel_posix, "detail": h})
            safe_host_loc += loc
            per_file.append({"file": rel_posix, "stratum": "stratum4_safe_host", "code_loc": loc})

    project_owned_loc = tier1_loc + tier2_loc + proof_lean_loc + safe_host_loc
    full_repo_loc = project_owned_loc + vendored_loc
    tier1_ratio = (tier1_loc / project_owned_loc) if project_owned_loc > 0 else 1.0
    full_ratio = (tier1_loc / full_repo_loc) if full_repo_loc > 0 else 1.0
    passed = (
        (project_owned_loc > 0)
        and (tier1_ratio <= max_tier1_ratio)
        and (len(lean_holes) == 0)
        and (len(py_violations) == 0)
    )
    return {
        "schema_version": "actioncert.dual_tcb.v1",
        "ok": passed,
        "passed": passed,
        "anti_goodhart_vendor_excluded": True,
        "max_tier1_ratio": max_tier1_ratio,
        "files_scanned_project": sum(
            1 for f in per_file if f["stratum"] != "stratum5_vendored_canon"
        ),
        "files_scanned_total": len(per_file),
        "strata_4_project_owned": {
            "tier1_spec_loc": tier1_loc,
            "tier2_model_loc": tier2_loc,
            "disjoint_proof_lean_loc": proof_lean_loc,
            "safe_host_python_loc": safe_host_loc,
            "total_project_owned_loc": project_owned_loc,
            "tier1_ratio": round(tier1_ratio, 6),
            "tier1_percent": round(tier1_ratio * 100.0, 4),
        },
        "stratum_5_vendored_canon": {
            "vendored_canon_loc": vendored_loc,
            "full_repo_loc": full_repo_loc,
            "full_repo_tier1_ratio": round(full_ratio, 6),
            "full_repo_tier1_percent": round(full_ratio * 100.0, 4),
        },
        "lean_holes_count": len(lean_holes),
        "lean_holes": lean_holes,
        "python_violations_count": len(py_violations),
        "python_violations": py_violations,
        "per_file": per_file,
    }


def run_hard_negative_self_tests() -> dict[str, Any]:
    """Execute 8 hard-negative scanner self-tests proving anti-Goodhart & comment/string resilience."""
    cases: list[tuple[str, bool]] = []

    # 1. Anti-Goodhart: 600-LOC vendored canon MUST NOT rescue a >5% project-owned Tier-1 breach.
    with tempfile.TemporaryDirectory() as td:
        r = Path(td)
        (r / "lean" / "ActionCert" / "Spec").mkdir(parents=True)
        (r / "lean" / "Vendor").mkdir(parents=True)
        (r / "lean" / "ActionCert" / "Spec" / "SecuritySpec.lean").write_text(
            "\n".join(f"def spec_{i} : Nat := {i}" for i in range(10)) + "\n", encoding="utf-8"
        )
        (r / "lean" / "ActionCert" / "Proof.lean").write_text(
            "\n".join(f"theorem t_{i} : True := trivial" for i in range(40)) + "\n",
            encoding="utf-8",
        )
        (r / "lean" / "Vendor" / "ConstellationCoreSingle.lean").write_text(
            "\n".join(f"def v_{i} : Nat := {i}" for i in range(600)) + "\n", encoding="utf-8"
        )
        rep = scan_trust_boundary(r, max_tier1_ratio=0.05)
        cases.append(
            (
                "anti_goodhart_vendor_excluded",
                (not rep["passed"]) and rep["strata_4_project_owned"]["tier1_ratio"] == 0.2,
            )
        )

    # 2. Lean sorry on same line after "--" inside string literal MUST be caught.
    s_dash = 'def bad : String := "https://example.com -- not a comment" ++ sorry\n'
    cases.append(
        (
            "reject_lean_sorry_after_string_double_dash",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_dash))),
        )
    )

    # 3. Lean sorry after escaped quote char literal MUST be caught.
    s_char = "def c : Char := '\\\"'\ndef bad : False := sorry\n"
    cases.append(
        (
            "reject_lean_sorry_after_quote_char_literal",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_char))),
        )
    )

    # 4. Lean hole after primed identifier (`s'`) MUST NOT be masked as char literal.
    s_prime = "theorem foo (s s' : Nat) : s = s := rfl\ntheorem evil : False := sorry\n"
    cases.append(
        (
            "reject_lean_hole_after_primed_ident",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_prime))),
        )
    )

    # 5. Lean native_decide after nested block comment MUST be caught.
    s_nested = "/- outer /- inner -/ -/\ntheorem bad_nd : True := by native_decide\n"
    cases.append(
        (
            "reject_lean_native_decide_after_nested_comment",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_nested))),
        )
    )

    # 6. Python eval() after string literal MUST be caught (zero exemptions).
    _, py_hits = scan_python_file('x = "eval(1)"\ny = eval("1 + 1")\n')
    cases.append(("reject_python_eval_after_string_literal", len(py_hits) == 1))

    # 7. Python subprocess shell=True and os.system() MUST be caught.
    _, shell_hits = scan_python_file('import os, subprocess\nsubprocess.run("ls", shell=True)\nos.system("echo x")\n')
    cases.append(("reject_python_shell_true_and_os_system", len(shell_hits) == 2))

    # 8. Benign Python string mentioning eval()/os.system() MUST NOT false-positive.
    _, clean_hits = scan_python_file('msg = "never call eval(x) or os.system(y)"\n')
    cases.append(("accept_benign_python_string_literal", len(clean_hits) == 0))

    all_ok = all(ok for _, ok in cases)
    return {
        "ok": all_ok,
        "total_cases": len(cases),
        "passed_cases": sum(1 for _, ok in cases if ok),
        "cases": [{"name": name, "passed": ok} for name, ok in cases],
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="ActionCert Anti-Goodhart Dual-TCB Auditor")
    ap.add_argument("cmd", nargs="?", choices=["boundary", "self-test"], default="boundary")
    ap.add_argument("--repo", default=".", help="Repository root")
    ap.add_argument("--max-tier1-ratio", type=float, default=0.05)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--write", default="", help="Optional output JSON path")
    ap.add_argument("--pretty", action="store_true")

    args = ap.parse_args(argv)
    if args.cmd == "self-test":
        res = run_hard_negative_self_tests()
        print(json.dumps(res, indent=2 if args.pretty else None))
        return 0 if res["ok"] else 2

    rep = scan_trust_boundary(Path(args.repo), max_tier1_ratio=args.max_tier1_ratio)
    if args.self_test:
        st_res = run_hard_negative_self_tests()
        rep["self_test"] = st_res
        rep["ok"] = bool(rep["passed"]) and bool(st_res["ok"])
        rep["passed"] = rep["ok"]

    text = json.dumps(rep, indent=2 if args.pretty else None) + "\n"
    if args.write:
        Path(args.write).parent.mkdir(parents=True, exist_ok=True)
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0 if rep["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
