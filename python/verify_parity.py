"""Verify bit-for-bit Lean-to-Python parity on all 128 golden vectors in `artifacts/golden_vectors.json`.

Computes exact field-level agreement (`agreement_rate`), Pearson `r` across `outcome_score`
(`pearson_r`), and `max_abs_drift`, writing a deterministic JSON receipt to
`artifacts/parity_receipt.json` (zero timestamps, zero host paths, LF-clean).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

import rat_ref  # noqa: E402


def _state_mask(dom: list[int] | tuple[int, ...], val: rat_ref.Valuation) -> int:
    acc = 0
    for f in dom:
        if val(f):
            acc += 1 << f
    return acc


def _verdict_code(v: str) -> int:
    if v == "independent":
        return 2
    if v == "read_only":
        return 1
    return 0


def evaluate_vector(vec: dict[str, Any]) -> tuple[bool, int, dict[str, Any]]:
    kind = vec["kind"]
    if kind == "rat_step":
        sys_obj = rat_ref.SYSTEM_REGISTRY[vec["system"]]
        active = list(vec["active"])
        val = rat_ref.val_of_true(vec["trues"])
        act = rat_ref.Action.parse(vec["action"])
        next_active = list(vec["next_active"])
        next_val = rat_ref.val_of_true(vec["next_trues"])
        init_y = [rat_ref.Lit(int(x["fluent"]), bool(x["pos"])) for x in vec["init_y"]]
        desc = rat_ref.active_desc(sys_obj, active)
        desc_next = rat_ref.active_desc(sys_obj, next_active)
        adm = rat_ref.is_admissible_desc(desc, val)
        ena = rat_ref.is_enabled_rat(sys_obj, active, act, val)
        step_ok = rat_ref.rat_step_bool(sys_obj, active, val, act, next_active, next_val, init_y)
        comp_next = rat_ref.next_modules(active, act)
        score = (
            (1 if adm else 0)
            + (2 if ena else 0)
            + (4 if step_ok else 0)
            + 8 * (_state_mask(desc_next.sig.all_fluents, next_val) % 64)
            + 512 * len(comp_next)
        )
        got = {
            "admissible": adm,
            "enabled": ena,
            "step_valid": step_ok,
            "computed_next_active": comp_next,
            "outcome_score": score,
        }
        matched = all(got[k] == vec[k] for k in got)
        return matched, score, got

    if kind == "acyclic_eval":
        sys_obj = rat_ref.SYSTEM_REGISTRY[vec["system"]]
        active = list(vec["active"])
        val = rat_ref.val_of_true(vec["trues"])
        act = rat_ref.Action.parse(vec["action"])
        next_active = list(vec["next_active"])
        init_y = [rat_ref.Lit(int(x["fluent"]), bool(x["pos"])) for x in vec["init_y"]]
        ord_fluents = list(vec["ord"])
        desc_next = rat_ref.active_desc(sys_obj, next_active)
        res = rat_ref.eval_acyclic_step(sys_obj, active, val, act, next_active, init_y, ord_fluents)
        has_succ = res is not None
        out_trues = [f for f in desc_next.sig.all_fluents if res is not None and res(f)]
        out_mask = _state_mask(desc_next.sig.all_fluents, res) if res is not None else 0
        score = (1 if has_succ else 0) + 4 * out_mask + 256 * len(next_active)
        got = {
            "has_successor": has_succ,
            "next_trues": out_trues,
            "outcome_score": score,
        }
        matched = all(got[k] == vec[k] for k in got)
        return matched, score, got

    if kind == "cyclic_closure":
        desc = rat_ref.build_cyclic_static_desc()
        val = rat_ref.val_of_true(vec["trues"])
        ce = rat_ref.is_ce(desc.sig.all_fluents, rat_ref.state_theory_desc(desc, val), val)
        score = (1 if ce else 0) + 4 * _state_mask(desc.sig.all_fluents, val)
        got = {"is_ce": ce, "outcome_score": score}
        return all(got[k] == vec[k] for k in got), score, got

    if kind == "ext_m":
        sys_obj = rat_ref.SYSTEM_REGISTRY["harness2"]
        v = rat_ref.val_of_true(vec["core_trues"])
        init_y = [rat_ref.Lit(3, bool(vec["skill_ready_init"]))]
        w = rat_ref.ext_m(sys_obj.mod_of(1).desc, [4], v, init_y)
        desc_ext = rat_ref.active_desc(sys_obj, [1])
        adm = rat_ref.is_admissible_desc(desc_ext, w)
        ext_trues = [f for f in desc_ext.sig.all_fluents if w(f)]
        can_exec = bool(w(4))
        score = (1 if adm else 0) + 4 * _state_mask(desc_ext.sig.all_fluents, w)
        got = {
            "admissible": adm,
            "ext_trues": ext_trues,
            "can_exec": can_exec,
            "outcome_score": score,
        }
        return all(got[k] == vec[k] for k in got), score, got

    if kind == "gamma_step":
        sys_obj = rat_ref.SYSTEM_REGISTRY[vec["system"]]
        act_t = list(vec["act_t"])
        act_next = list(vec["act_next"])
        fl_t = rat_ref.val_of_true(vec["fl_t"])
        fl_next = rat_ref.val_of_true(vec["fl_next"])
        act = rat_ref.Action.parse(vec["action"])
        init_y = [rat_ref.Lit(int(x["fluent"]), bool(x["pos"])) for x in vec["init_y"]]
        amb = rat_ref.ambient_fluents(sys_obj)
        rules = rat_ref.gamma_step_fluent_rules(sys_obj, act_t, fl_t, act, act_next, init_y)
        gamma_ok = rat_ref.is_ce(amb, rules, fl_next)
        vis_a = rat_ref.vis_action(sys_obj, set(act_t), act)
        vis_cnt = sum(1 for f in amb if rat_ref.vis_fluent(sys_obj, set(act_next), f))
        score = (
            (1 if gamma_ok else 0)
            + (2 if vis_a else 0)
            + 4 * vis_cnt
            + 64 * (_state_mask(amb, fl_next) % 32)
        )
        got = {
            "vis_action": vis_a,
            "vis_fluent_count": vis_cnt,
            "gamma_ce": gamma_ok,
            "outcome_score": score,
        }
        return all(got[k] == vec[k] for k in got), score, got

    if kind == "phantom_inertia":
        buggy = bool(vec["buggy_no_vis"])
        reg0 = bool(vec["reg0"])
        reg1 = bool(vec["reg1"])
        if buggy:
            theory = [rat_ref.CausalRule(rat_ref.Head.of_lit(rat_ref.Lit(1, reg0)), rat_ref.Formula.of_lit(rat_ref.Lit(1, reg0)))]
        else:
            theory = [rat_ref.CausalRule(rat_ref.Head.of_lit(rat_ref.Lit(1, False)), rat_ref.Formula.top())]
        ce = rat_ref.is_ce([1], theory, lambda _: reg1)
        score = (1 if ce else 0) + (2 if buggy else 0) + (4 if reg0 else 0) + (8 if reg1 else 0)
        got = {"is_ce": ce, "outcome_score": score}
        return all(got[k] == vec[k] for k in got), score, got

    if kind == "extension_check":
        sys_obj = rat_ref.SYSTEM_REGISTRY[vec["system"]]
        active = list(vec["active"])
        mod_id = int(vec["module_id"])
        q_ord = list(vec["q_ord"])
        s_ref = rat_ref.val_of_true(vec["ref_trues"])
        is_indep = rat_ref.check_independent_ext(sys_obj, active, mod_id, s_ref)
        is_ro = rat_ref.check_read_only_ext(sys_obj, active, mod_id, q_ord, s_ref)
        verdict = rat_ref.check_rat_extension(sys_obj, active, mod_id, q_ord, s_ref)
        score = (
            _verdict_code(verdict)
            + 4 * mod_id
            + 32 * len(active)
            + (128 if is_indep else 0)
            + (256 if is_ro else 0)
        )
        got = {
            "is_independent": is_indep,
            "is_read_only": is_ro,
            "verdict": verdict,
            "outcome_score": score,
        }
        return all(got[k] == vec[k] for k in got), score, got

    if kind == "comm_check":
        sys_obj = rat_ref.SYSTEM_REGISTRY[vec["system"]]
        active = list(vec["active"])
        mod_m = int(vec["mod_m"])
        mod_n = int(vec["mod_n"])
        s_ref = rat_ref.val_of_true(vec["ref_trues"])
        ok = rat_ref.check_joint_commutativity(sys_obj, active, mod_m, mod_n, s_ref)
        score = (1 if ok else 0) + 4 * mod_m + 32 * mod_n + 256 * len(active)
        got = {"commutes": ok, "outcome_score": score}
        return all(got[k] == vec[k] for k in got), score, got

    raise ValueError(f"Unsupported golden vector kind: {kind!r}")


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def verify_golden_vectors(vectors_path: Path) -> dict[str, Any]:
    raw_bytes = vectors_path.read_bytes()
    payload = json.loads(raw_bytes.decode("utf-8"))
    vectors: list[dict[str, Any]] = payload["vectors"]

    exact_matches = 0
    family_totals: dict[str, int] = {}
    family_matches: dict[str, int] = {}
    lean_scores: list[float] = []
    py_scores: list[float] = []
    mismatches: list[dict[str, Any]] = []
    max_abs_drift = 0.0

    for vec in vectors:
        fam = str(vec["family"])
        family_totals[fam] = family_totals.get(fam, 0) + 1
        matched, py_score, got = evaluate_vector(vec)
        lean_score = int(vec["outcome_score"])
        lean_scores.append(float(lean_score))
        py_scores.append(float(py_score))
        drift = abs(float(lean_score) - float(py_score))
        max_abs_drift = max(max_abs_drift, drift)
        if matched:
            exact_matches += 1
            family_matches[fam] = family_matches.get(fam, 0) + 1
        else:
            mismatches.append(
                {
                    "id": vec["id"],
                    "family": fam,
                    "kind": vec["kind"],
                    "expected": {k: vec[k] for k in got},
                    "got": got,
                }
            )

    total = len(vectors)
    agreement_rate = exact_matches / total if total else 0.0
    r_val = _pearson_r(lean_scores, py_scores)
    return {
        "schema_version": "actioncert.parity_receipt.v1",
        "paper_arxiv": payload.get("paper_arxiv", "2611.12300"),
        "lean_toolchain": payload.get("lean_toolchain", "leanprover/lean4:v4.37.0"),
        "constellation_core_version": payload.get("constellation_core_version", "1.5.0"),
        "golden_vectors_relpath": "artifacts/golden_vectors.json",
        "golden_vectors_sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "total_vectors": total,
        "exact_matches": exact_matches,
        "agreement_rate": agreement_rate,
        "pearson_r": round(r_val, 12),
        "max_abs_drift": max_abs_drift,
        "family_totals": family_totals,
        "family_matches": family_matches,
        "mismatch_count": len(mismatches),
        "mismatches": mismatches,
        "pass": (
            total >= 120
            and exact_matches == total
            and agreement_rate == 1.0
            and abs(r_val - 1.0) <= 1e-12
            and max_abs_drift == 0.0
        ),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Lean-to-Python RAT golden-vector parity.")
    parser.add_argument(
        "--vectors",
        type=Path,
        default=REPO_ROOT / "artifacts" / "golden_vectors.json",
        help="Path to golden_vectors.json",
    )
    parser.add_argument(
        "--write",
        type=Path,
        default=REPO_ROOT / "artifacts" / "parity_receipt.json",
        help="Output path for parity_receipt.json",
    )
    parser.add_argument(
        "--no-write",
        action="store_true",
        help="Skip writing parity_receipt.json to disk.",
    )
    parser.add_argument("--strict", action="store_true", help="Exit nonzero on any mismatch.")
    parser.add_argument("--pretty", action="store_true", help="Pretty-print summary JSON to stdout.")
    args = parser.parse_args(argv)

    receipt = verify_golden_vectors(args.vectors)
    rendered = json.dumps(receipt, indent=2) + "\n"
    if not args.no_write:
        args.write.parent.mkdir(parents=True, exist_ok=True)
        args.write.write_text(rendered, encoding="utf-8", newline="\n")

    if args.pretty:
        print(rendered, end="")
    else:
        print(
            f"PARITY {'PASS' if receipt['pass'] else 'FAIL'}: "
            f"{receipt['exact_matches']}/{receipt['total_vectors']} "
            f"(agreement_rate={receipt['agreement_rate']}, pearson_r={receipt['pearson_r']}, "
            f"max_abs_drift={receipt['max_abs_drift']})"
        )
    if args.strict and not receipt["pass"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
