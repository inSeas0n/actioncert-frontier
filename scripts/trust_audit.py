#!/usr/bin/env python3
"""Anti-Goodhart Dual-TCB boundary auditor and 18/18 hard-negative self-test for ActionCert.

Enforces:
- 4-strata project-owned partition:
    Stratum 1 (Tier-1 SecuritySpec): lean/ActionCert/Spec/SecuritySpec.lean (<= 5.0% project LOC)
    Stratum 2 (Tier-2 Models):       lean/ActionCert/Syntax.lean, lean/ActionCert/Semantics.lean
    Stratum 3 (Disjoint Proofs):     remaining lean/**/*.lean (excluding Vendor/ and lean/neg/)
    Stratum 4 (Safe Host Code):      python/**/*.py, scripts/*.py
- Stratum 5 (Vendored Shared Proof Canon): lean/Vendor/ConstellationCoreSingle.lean
  STRICTLY EXCLUDED from both Tier-1 numerator and denominator.
- Hardened Lean scanner handling nested comments, raw strings (`r#"..."#`), interpolated strings
  (`s!"...{expr}..."`), primed identifiers, char literals, and trust-bypass keywords
  (`sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`).
- Zero-exemption Python `tokenize` LOC counter + stdlib `ast.parse` security scanner.
"""

from __future__ import annotations

import argparse
import ast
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

LEAN_HOLE_RE = re.compile(
    r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|implemented_by|extern)\b"
)
LEAN_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\n])|[^'\\\n])'")
PY_FORBIDDEN_CALLS = {"eval", "exec", "__import__"}
PY_FORBIDDEN_ATTRS = {
    ("os", "system"),
    ("os", "popen"),
    ("pickle", "loads"),
    ("builtins", "eval"),
    ("builtins", "exec"),
    ("builtins", "__import__"),
}
PY_FORBIDDEN_MODULES = {"ctypes", "cffi", "importlib"}
PY_FORBIDDEN_STAR_IMPORTS = {"os", "subprocess", "pickle", "builtins", "ctypes", "cffi", "importlib"}
PY_FORBIDDEN_GETATTR_NAMES = {"eval", "exec", "__import__", "system", "popen", "loads"}


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def _match_raw_string_open(src: str, i: int) -> tuple[int, int] | None:
    """Match Lean raw string opener `r#...#"` (at least one `#`, `r` not preceded by ident char).

    Returns `(num_hashes, next_index_after_open_quote)` or `None`.
    """
    n = len(src)
    if src[i] != "r" or (i > 0 and _is_lean_ident_char(src[i - 1])):
        return None
    j = i + 1
    while j < n and src[j] == "#":
        j += 1
    hashes = j - (i + 1)
    if hashes >= 1 and j < n and src[j] == '"':
        return hashes, j + 1
    return None


def _match_interp_string_open(src: str, i: int) -> int | None:
    """Match any Lean interpolated string opener `<ident>!"` (e.g. `s!"`, `m!"`, `f!"`)."""
    n = len(src)
    if src[i] == "!" and i + 1 < n and src[i + 1] == '"' and i > 0 and _is_lean_ident_char(src[i - 1]):
        return i + 2
    return None


def _scan_lean(src: str, *, blank_strings: bool) -> str:
    """Single-pass state-machine Lean lexer stripping comments and optionally string/char contents.

    Correctly handles nested `/- ... -/` comments, `--` line comments, raw strings `r#"..."#`
    (where backslashes do NOT escape quotes), interpolated strings `s!"...{expr}..."` /
    `m!"...{expr}..."` (preserving live Lean code inside `{...}`), char literals, and primed
    identifiers (`s'`).
    """
    out: list[str] = []
    i, n = 0, len(src)
    comment_depth = 0
    # Stack frames:
    #   ("str",)                normal string "..."
    #   ("raw", hashes)         raw string r#..."...#...
    #   ("interp",)             inside interpolated string s!"..."
    #   ("interp_code", depth)  inside `{ ... }` code region of an interpolated string
    stack: list[tuple[str, int]] = []

    def emit(text: str, *, is_lit: bool) -> None:
        if not blank_strings or not is_lit:
            out.append(text)
            return
        for c in text:
            out.append("\n" if c == "\n" else " ")

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if comment_depth > 0:
            if ch == "/" and nxt == "-":
                comment_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                comment_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        top_kind = stack[-1][0] if stack else "code"

        if top_kind == "raw":
            hashes = stack[-1][1]
            if ch == '"' and src[i + 1 : i + 1 + hashes] == "#" * hashes:
                emit(src[i : i + 1 + hashes], is_lit=True)
                i += 1 + hashes
                stack.pop()
            else:
                emit(ch, is_lit=True)
                i += 1
            continue

        if top_kind == "str":
            if ch == "\\" and i + 1 < n:
                emit(src[i : i + 2], is_lit=True)
                i += 2
                continue
            emit(ch, is_lit=True)
            if ch == '"':
                stack.pop()
            i += 1
            continue

        if top_kind == "interp":
            if ch == "\\" and i + 1 < n:
                emit(src[i : i + 2], is_lit=True)
                i += 2
                continue
            if ch == "{":
                emit(ch, is_lit=True)
                stack.append(("interp_code", 1))
                i += 1
                continue
            if ch == '"':
                emit(ch, is_lit=True)
                stack.pop()
                i += 1
                continue
            emit(ch, is_lit=True)
            i += 1
            continue

        # Code mode (top-level or inside `{ ... }` interpolation)
        if top_kind == "interp_code":
            if ch == "{":
                stack[-1] = ("interp_code", stack[-1][1] + 1)
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                depth_now = stack[-1][1] - 1
                if depth_now == 0:
                    stack.pop()
                    emit(ch, is_lit=True)
                else:
                    stack[-1] = ("interp_code", depth_now)
                    out.append(ch)
                i += 1
                continue

        if ch == "/" and nxt == "-":
            comment_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue

        raw_m = _match_raw_string_open(src, i)
        if raw_m is not None:
            hashes, next_i = raw_m
            emit(src[i:next_i], is_lit=True)
            stack.append(("raw", hashes))
            i = next_i
            continue

        interp_next = _match_interp_string_open(src, i)
        if interp_next is not None:
            emit(src[i:interp_next], is_lit=True)
            stack.append(("interp", 0))
            i = interp_next
            continue

        if ch == '"':
            emit(ch, is_lit=True)
            stack.append(("str", 0))
            i += 1
            continue

        if ch == "'" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            m = LEAN_CHAR_LIT_RE.match(src, i)
            if m:
                emit(m.group(0), is_lit=True)
                i = m.end()
                continue

        out.append(ch)
        i += 1

    return "".join(out)


def strip_lean_comments(src: str) -> str:
    """Strip Lean line (--) and nested block (/- ... -/) comments preserving literals."""
    return _scan_lean(src, blank_strings=False)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean comments and mask non-interpolated string/char literals for hole scanning."""
    return _scan_lean(src, blank_strings=True)


def count_nonblank_lines(text: str) -> int:
    return sum(1 for ln in text.splitlines() if ln.strip())


def _scan_python_ast_violations(src: str) -> list[str]:
    """Stdlib `ast.parse` security scanner catching direct, multiline, aliased, and shell=True calls."""
    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        return [f"L{exc.lineno or 1}: Python SyntaxError prevents AST audit ({exc.msg})"]

    hits: list[str] = []
    module_aliases: dict[str, str] = {}
    symbol_aliases: dict[str, tuple[str, str]] = {}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".", 1)[0]
                local_name = alias.asname or root_mod
                module_aliases[local_name] = alias.name
                if root_mod in PY_FORBIDDEN_MODULES:
                    hits.append(f"L{node.lineno}: forbidden module import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".", 1)[0]
            if root_mod in PY_FORBIDDEN_MODULES:
                hits.append(f"L{node.lineno}: forbidden module import from {mod}")
            for alias in node.names:
                if alias.name == "*" and root_mod in PY_FORBIDDEN_STAR_IMPORTS:
                    hits.append(f"L{node.lineno}: forbidden star import from {mod} import *")
                    continue
                local_name = alias.asname or alias.name
                symbol_aliases[local_name] = (mod, alias.name)
                if (mod, alias.name) in PY_FORBIDDEN_ATTRS:
                    hits.append(f"L{node.lineno}: forbidden import from {mod} import {alias.name}")

    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            fname = node.id
            if fname in PY_FORBIDDEN_CALLS:
                hits.append(f"L{node.lineno}: forbidden builtin reference {fname}")
            elif fname in symbol_aliases and symbol_aliases[fname] in PY_FORBIDDEN_ATTRS:
                mod, orig = symbol_aliases[fname]
                hits.append(f"L{node.lineno}: forbidden imported symbol {mod}.{orig}")
        elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            real_mod = module_aliases.get(node.value.id, node.value.id)
            if (real_mod, node.attr) in PY_FORBIDDEN_ATTRS:
                hits.append(f"L{node.lineno}: forbidden attr {real_mod}.{node.attr}")
        elif isinstance(node, ast.Call):
            if (
                isinstance(node.func, ast.Name)
                and node.func.id == "getattr"
                and len(node.args) >= 2
                and isinstance(node.args[1], ast.Constant)
                and node.args[1].value in PY_FORBIDDEN_GETATTR_NAMES
            ):
                hits.append(f"L{node.lineno}: forbidden dynamic getattr(..., {node.args[1].value!r})")
            for kw in node.keywords:
                if kw.arg == "shell":
                    is_literal_false = isinstance(kw.value, ast.Constant) and kw.value.value is False
                    if not is_literal_false:
                        hits.append(f"L{node.lineno}: forbidden subprocess shell=True/non-False")
                elif kw.arg is None and isinstance(kw.value, ast.Dict):
                    for k_node, v_node in zip(kw.value.keys, kw.value.values, strict=False):
                        if isinstance(k_node, ast.Constant) and k_node.value == "shell":
                            is_literal_false = isinstance(v_node, ast.Constant) and v_node.value is False
                            if not is_literal_false:
                                hits.append(f"L{node.lineno}: forbidden unpacked **{{'shell': ...}}")
    return hits


def scan_python_file(src: str) -> tuple[int, list[str]]:
    """Zero-exemption Python `tokenize` LOC counter + stdlib `ast.parse` security scanner."""
    code_lines: set[int] = set()
    tokens = list(tokenize.generate_tokens(io.StringIO(src).readline))

    prev_sig_type: int | None = None
    for idx, tok in enumerate(tokens):
        ttype, _, (srow, _), (erow, _), _ = tok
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
        prev_sig_type = ttype
    hits = _scan_python_ast_violations(src)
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
    """Execute 18 hard-negative & benign-control scanner self-tests."""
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

    # 6. Lean sorry inside interpolated string s!"{sorry}" MUST be caught.
    s_interp = 'def bad_interp : String := s!"prefix-{sorry}-suffix"\n'
    cases.append(
        (
            "reject_lean_sorry_in_interpolated_string",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_interp))),
        )
    )

    # 7. Lean sorry inside Std.Format interpolation f!"{sorry}" MUST be caught.
    f_interp = 'def bad_fmt : Std.Format := f!"hi {(sorry : Nat)}"\n'
    cases.append(
        (
            "reject_lean_sorry_in_format_interpolated_string",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(f_interp))),
        )
    )

    # 7. Lean sorry immediately after raw string ending with backslash r#"\"# MUST be caught.
    s_raw = 'def bad_raw : String := r#"\\"# ++ sorry\n'
    cases.append(
        (
            "reject_lean_sorry_after_raw_string_backslash",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_raw))),
        )
    )

    # 8. Lean axiom / unsafe / implemented_by / extern MUST ALL be caught.
    s_bypass = (
        "axiom forged : False\n"
        "unsafe def badCast (x : Nat) : Nat := x\n"
        "@[implemented_by badCast] def goodCast (x : Nat) : Nat := x\n"
        '@[extern "c_evil"] opaque evilFn : Nat → Nat\n'
    )
    bypass_tokens = set(LEAN_HOLE_RE.findall(strip_lean_comments_and_strings(s_bypass)))
    cases.append(
        (
            "reject_lean_axiom_unsafe_implemented_by_extern",
            {"axiom", "unsafe", "implemented_by", "extern"}.issubset(bypass_tokens),
        )
    )

    # 9. Benign Lean interpolated string and `#print axioms` MUST NOT false-positive.
    s_ok_lean = (
        'def actTag (id : Nat) : String := s!"ord:{id}"\n'
        'def rawOk : String := r#"sorry axiom unsafe"#\n'
        "#print axioms actTag\n"
    )
    cases.append(
        (
            "accept_benign_lean_interp_raw_and_print_axioms",
            not bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_ok_lean))),
        )
    )

    # 10. Python eval() after string literal MUST be caught (zero exemptions).
    _, py_hits = scan_python_file('x = "eval(1)"\ny = eval("1 + 1")\n')
    cases.append(("reject_python_eval_after_string_literal", len(py_hits) == 1))

    # 11. Python multiline call `eval(\n"1 + 1"\n)` MUST be caught by AST scanner.
    _, ml_hits = scan_python_file('y = eval(\n    "1 + 1"\n)\n')
    cases.append(("reject_python_multiline_eval_call", len(ml_hits) == 1))

    # 12. Python `from os import system` MUST be caught even with alias.
    _, from_hits = scan_python_file('from os import system as run_sh\nrun_sh("echo hi")\n')
    cases.append(("reject_python_from_os_import_system", len(from_hits) >= 2))

    # 13. Python `import os as o; o.system(...)` MUST be caught.
    _, alias_hits = scan_python_file('import os as o\no.system("echo hi")\n')
    cases.append(("reject_python_aliased_os_system", len(alias_hits) == 1))

    # 14. Python `builtins.eval` and `import ctypes` MUST be caught.
    _, b_hits = scan_python_file('import builtins as b, ctypes\nb.eval("1 + 1")\n')
    cases.append(("reject_python_builtins_eval_and_ctypes", len(b_hits) >= 2))

    # 15. Python subprocess shell=True (including multiline) and os.system() MUST be caught.
    _, shell_hits = scan_python_file(
        'import os, subprocess\nsubprocess.run(\n    "ls",\n    shell=(\n        True\n    ),\n)\nos.system("echo x")\n'
    )
    cases.append(("reject_python_shell_true_and_os_system", len(shell_hits) == 2))

    # 17. Python bare alias (`f = eval`), star import (`from os import *`), and `**{"shell": True}` MUST be caught.
    _, ev_hits = scan_python_file(
        'from os import *\nimport subprocess\nf = eval\nf("1+1")\nsubprocess.run("ls", **{"shell": True})\n'
    )
    cases.append(("reject_python_alias_eval_star_import_and_kwargs_shell", len(ev_hits) >= 3))

    # 18. Benign Python string mentioning eval()/os.system() MUST NOT false-positive.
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
