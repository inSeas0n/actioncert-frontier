"""Positive and hard-negative parity & governance test suite for ActionCert (arXiv:2611.12300)."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
for p in (str(REPO_ROOT / "python"), str(REPO_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

import rat_ref  # noqa: E402
from verify_parity import main as verify_parity_main  # noqa: E402
from verify_parity import verify_golden_vectors  # noqa: E402

from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary  # noqa: E402

# ---------------------------------------------------------------------------
# 1. Golden Vector Bit-for-Bit Parity (128/128, r = 1.0, max_abs_drift = 0.0)
# ---------------------------------------------------------------------------


def test_golden_vectors_full_parity() -> None:
    gv_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    assert gv_path.is_file()
    receipt = verify_golden_vectors(gv_path)
    assert receipt["pass"] is True
    assert receipt["total_vectors"] >= 120
    assert receipt["total_vectors"] == 128
    assert receipt["exact_matches"] == 128
    assert receipt["agreement_rate"] == 1.0
    assert receipt["pearson_r"] == 1.0
    assert receipt["max_abs_drift"] == 0.0
    assert receipt["mismatch_count"] == 0
    assert len(receipt["family_totals"]) == 8
    assert all(v == 16 for v in receipt["family_totals"].values())


def test_parity_receipt_matches_disk() -> None:
    rec_path = REPO_ROOT / "artifacts" / "parity_receipt.json"
    assert rec_path.is_file()
    disk = json.loads(rec_path.read_text(encoding="utf-8"))
    live = verify_golden_vectors(REPO_ROOT / "artifacts" / "golden_vectors.json")
    assert disk == live


# ---------------------------------------------------------------------------
# 2. T1–T6 Semantics & Sharpness Counterexamples
# ---------------------------------------------------------------------------


def test_t1_fixed_k_vs_reconfiguration() -> None:
    sys_oh = rat_ref.build_openhands_system()
    assert rat_ref.next_modules([], rat_ref.Action.ord(0)) == []
    assert rat_ref.next_modules([], rat_ref.Action.load(1)) == [1]
    assert rat_ref.next_modules([1], rat_ref.Action.unload(1)) == []
    # Duplicate load / absent unload are blocked
    assert not rat_ref.is_enabled_rat(sys_oh, [1], rat_ref.Action.load(1), rat_ref.val_of_true([0]))
    assert not rat_ref.is_enabled_rat(sys_oh, [], rat_ref.Action.unload(1), rat_ref.val_of_true([0]))


def test_t2_acyclic_unique_vs_cyclic_two_closures() -> None:
    # Acyclic Harness2 skill_ro gives unique successor deterministically
    sys_h2 = rat_ref.build_harness2_system()
    ord_f = [0, 1, 2, 3, 4]
    succ_free = rat_ref.eval_acyclic_step(
        sys_h2, [], rat_ref.val_of_true([]), rat_ref.Action.load(1), [1], [rat_ref.Lit(3, True)], ord_f
    )
    assert succ_free is not None and succ_free(3) is True and succ_free(4) is True
    succ_locked = rat_ref.eval_acyclic_step(
        sys_h2, [], rat_ref.val_of_true([0]), rat_ref.Action.load(1), [1], [rat_ref.Lit(3, True)], ord_f
    )
    assert succ_locked is not None and succ_locked(3) is True and succ_locked(4) is False

    # Sharpness: cyclic static laws (a <-> b) admit TWO distinct closures (0,0) and (1,1)
    cyc = rat_ref.build_cyclic_static_desc()
    s00 = rat_ref.val_of_true([])
    s11 = rat_ref.val_of_true([0, 1])
    s10 = rat_ref.val_of_true([0])
    assert rat_ref.is_ce(cyc.sig.all_fluents, rat_ref.state_theory_desc(cyc, s00), s00)
    assert rat_ref.is_ce(cyc.sig.all_fluents, rat_ref.state_theory_desc(cyc, s11), s11)
    assert not rat_ref.is_ce(cyc.sig.all_fluents, rat_ref.state_theory_desc(cyc, s10), s10)


def test_t3_independent_ext_and_sec53_blocker() -> None:
    sys_oh = rat_ref.build_openhands_system()
    assert rat_ref.check_independent_ext(sys_oh, [], 1, rat_ref.val_of_true([]))

    # Sec. 5.3 sharpness counterexample: enabled load(0) from {taskDone} has ZERO successors!
    sys_53 = rat_ref.build_sec53_system()
    s_done = rat_ref.val_of_true([0])
    assert rat_ref.is_enabled_rat(sys_53, [], rat_ref.Action.load(0), s_done) is True
    for candidate in (rat_ref.val_of_true([]), rat_ref.val_of_true([0])):
        assert not rat_ref.rat_step_bool(sys_53, [], s_done, rat_ref.Action.load(0), [0], candidate, [])


def test_t4_readonly_ext_and_cond3_violation() -> None:
    sys_h2 = rat_ref.build_harness2_system()
    assert rat_ref.check_read_only_ext(sys_h2, [], 1, [4], rat_ref.val_of_true([2]))
    assert rat_ref.check_rat_extension(sys_h2, [], 1, [4], rat_ref.val_of_true([2])) == "read_only"

    # Sharpness: Condition (iii) violation blocks core finishTask when reg=true
    sys_blk = rat_ref.build_t4_blocking_system()
    assert rat_ref.rat_step_bool(sys_blk, [], rat_ref.val_of_true([]), rat_ref.Action.ord(0), [], rat_ref.val_of_true([0]), [])
    assert not rat_ref.is_enabled_rat(sys_blk, [0], rat_ref.Action.ord(0), rat_ref.val_of_true([1, 2]))


def test_t5_commutativity_and_witnesses_a_b() -> None:
    sys_h2 = rat_ref.build_harness2_system()
    s0 = rat_ref.val_of_true([2])
    assert rat_ref.check_joint_commutativity(sys_h2, [], 2, 3, s0)
    assert rat_ref.check_joint_commutativity(sys_h2, [], 3, 2, s0)
    # Load order audit;cache vs cache;audit reach identical state {holdoutSealed=True, audit=False, cache=False}
    assert rat_ref.rat_step_bool(sys_h2, [], s0, rat_ref.Action.load(2), [2], s0, [rat_ref.Lit(5, False)])
    assert rat_ref.rat_step_bool(sys_h2, [2], s0, rat_ref.Action.load(3), [2, 3], s0, [rat_ref.Lit(6, False)])
    assert rat_ref.rat_step_bool(sys_h2, [], s0, rat_ref.Action.load(3), [3], s0, [rat_ref.Lit(6, False)])
    assert rat_ref.rat_step_bool(sys_h2, [3], s0, rat_ref.Action.load(2), [3, 2], s0, [rat_ref.Lit(5, False)])

    # Witness A: missing Hyp. (iv) — load(0);load(1) chains from trues=[] to {0}, load(1);load(0) cannot!
    wit_a = rat_ref.build_t5_witness_a_system()
    assert rat_ref.rat_step_bool(wit_a, [], rat_ref.val_of_true([]), rat_ref.Action.load(0), [0], rat_ref.val_of_true([]), [rat_ref.Lit(0, False)])
    assert rat_ref.rat_step_bool(wit_a, [0], rat_ref.val_of_true([]), rat_ref.Action.load(1), [0, 1], rat_ref.val_of_true([0]), [rat_ref.Lit(1, False)])
    assert not rat_ref.rat_step_bool(wit_a, [1], rat_ref.val_of_true([]), rat_ref.Action.load(0), [1, 0], rat_ref.val_of_true([0]), [rat_ref.Lit(0, False)])

    # Witness B: connect (ord 0) sets connected=True; unload(0);load(0) never restores private fluent 0 = True
    wit_b = rat_ref.build_t5_witness_b_system()
    assert rat_ref.rat_step_bool(wit_b, [0], rat_ref.val_of_true([]), rat_ref.Action.ord(0), [0], rat_ref.val_of_true([0]), [])
    assert rat_ref.rat_step_bool(wit_b, [0], rat_ref.val_of_true([0]), rat_ref.Action.unload(0), [], rat_ref.val_of_true([]), [])
    assert rat_ref.rat_step_bool(wit_b, [], rat_ref.val_of_true([]), rat_ref.Action.load(0), [0], rat_ref.val_of_true([]), [rat_ref.Lit(0, False)])
    assert not rat_ref.rat_step_bool(wit_b, [], rat_ref.val_of_true([]), rat_ref.Action.load(0), [0], rat_ref.val_of_true([0]), [rat_ref.Lit(0, False)])

    # Verify t5_07_witA_load0_ok and t5_13_witB_connect_sets_true in golden_vectors.json have step_valid=True
    gv = json.loads((REPO_ROOT / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8"))
    by_id = {v["id"]: v for v in gv["vectors"]}
    assert by_id["t5_07_witA_load0_ok"]["step_valid"] is True
    assert by_id["t5_08_witA_load0_then_load1_ok"]["trues"] == []
    assert by_id["t5_08_witA_load0_then_load1_ok"]["step_valid"] is True
    assert by_id["t5_13_witB_connect_sets_true"]["step_valid"] is True


def test_t6_gamma_visibility_and_phantom_inertia() -> None:
    sys_oh = rat_ref.build_openhands_system()
    amb = rat_ref.ambient_fluents(sys_oh)
    # Unloading extra MUST ground absent fluent 2 to False
    rules_unload = rat_ref.gamma_step_fluent_rules(
        sys_oh, [1], rat_ref.val_of_true([0, 2]), rat_ref.Action.unload(1), [], []
    )
    assert rat_ref.is_ce(amb, rules_unload, rat_ref.val_of_true([0]))
    assert not rat_ref.is_ce(amb, rules_unload, rat_ref.val_of_true([0, 2]))


# ---------------------------------------------------------------------------
# 3. Four Executable Agent Harness Models
# ---------------------------------------------------------------------------


def test_deepseek_table1_all_7_stages() -> None:
    ds = rat_ref.build_deepseek_system()
    pol_init = [rat_ref.Lit(7, False), rat_ref.Lit(8, False)]
    s0 = rat_ref.val_of_true([0])
    s1 = rat_ref.val_of_true([0, 7, 8])
    s2 = rat_ref.val_of_true([1, 7, 8])
    s3 = rat_ref.val_of_true([5, 7])
    s4 = rat_ref.val_of_true([5, 7, 8])
    s5 = rat_ref.val_of_true([2, 7, 8])
    s6 = rat_ref.val_of_true([2])
    s7 = rat_ref.val_of_true([6])
    s8 = rat_ref.val_of_true([3])
    s9 = rat_ref.val_of_true([3, 7, 8])
    s10 = rat_ref.val_of_true([4, 7, 8])

    assert rat_ref.rat_step_bool(ds, [], s0, rat_ref.Action.load(1), [1], s0, pol_init)
    assert not rat_ref.is_enabled_rat(ds, [1], rat_ref.Action.ord(11), s0)
    assert rat_ref.rat_step_bool(ds, [1], s0, rat_ref.Action.ord(0), [1], s1, [])
    assert rat_ref.rat_step_bool(ds, [1], s1, rat_ref.Action.ord(1), [1], s2, [])
    assert rat_ref.rat_step_bool(ds, [1], s2, rat_ref.Action.ord(25), [1], s3, [])
    assert not rat_ref.is_enabled_rat(ds, [1], rat_ref.Action.ord(12), s3)
    assert rat_ref.rat_step_bool(ds, [1], s3, rat_ref.Action.ord(0), [1], s4, [])
    assert rat_ref.rat_step_bool(ds, [1], s4, rat_ref.Action.ord(12), [1], s5, [])
    assert rat_ref.rat_step_bool(ds, [1], s5, rat_ref.Action.unload(1), [], s6, [])
    assert rat_ref.rat_step_bool(ds, [], s6, rat_ref.Action.ord(26), [], s7, [])
    assert rat_ref.rat_step_bool(ds, [], s7, rat_ref.Action.ord(13), [], s8, [])
    assert rat_ref.rat_step_bool(ds, [], s8, rat_ref.Action.load(1), [1], s8, pol_init)
    assert not rat_ref.is_enabled_rat(ds, [1], rat_ref.Action.ord(14), s8)
    assert rat_ref.rat_step_bool(ds, [1], s8, rat_ref.Action.ord(0), [1], s9, [])
    assert rat_ref.rat_step_bool(ds, [1], s9, rat_ref.Action.ord(14), [1], s10, [])


def test_pi_three_workflows() -> None:
    pe = rat_ref.build_pi_echo_system()
    assert rat_ref.rat_step_bool(pe, [], rat_ref.val_of_true([]), rat_ref.Action.load(1), [1], rat_ref.val_of_true([0]), [rat_ref.Lit(0, True), rat_ref.Lit(1, False)])
    assert not rat_ref.is_enabled_rat(pe, [1], rat_ref.Action.ord(0), rat_ref.val_of_true([1]))

    pp = rat_ref.build_pi_plan_system()
    assert not rat_ref.is_enabled_rat(pp, [1], rat_ref.Action.ord(0), rat_ref.val_of_true([1]))
    assert rat_ref.rat_step_bool(pp, [1], rat_ref.val_of_true([]), rat_ref.Action.ord(0), [1], rat_ref.val_of_true([0]), [])

    ps = rat_ref.build_pi_search_system()
    assert not rat_ref.is_enabled_rat(ps, [1], rat_ref.Action.ord(0), rat_ref.val_of_true([]))
    assert rat_ref.is_enabled_rat(ps, [1], rat_ref.Action.ord(1), rat_ref.val_of_true([]))
    assert rat_ref.is_enabled_rat(ps, [1], rat_ref.Action.ord(0), rat_ref.val_of_true([0]))


def test_harness2_extension_checker_fail_closed() -> None:
    h2 = rat_ref.build_harness2_system()
    s0 = rat_ref.val_of_true([2])
    assert rat_ref.check_rat_extension(h2, [], 1, [4], s0) == "read_only"
    assert rat_ref.check_rat_extension(h2, [], 2, [], s0) == "independent"
    assert rat_ref.check_rat_extension(h2, [], 3, [], s0) == "independent"
    assert rat_ref.check_rat_extension(h2, [], 4, [], s0) == "rejected"
    assert not rat_ref.check_joint_commutativity(h2, [], 2, 4, s0)
    assert not rat_ref.check_joint_commutativity(h2, [], 2, 2, s0)


def test_all_harness_models_well_formed_and_h2_adv_blocks_cond3() -> None:
    for name, sys_obj in rat_ref.SYSTEM_REGISTRY.items():
        assert rat_ref.check_well_formed_desc(sys_obj.core), f"{name}.core not well-formed"
        for mid in sys_obj.modules:
            assert rat_ref.check_well_formed_desc(sys_obj.mod_of(mid).desc), (
                f"{name}.mod({mid}) not well-formed"
            )

    # Confirm h2PolicyAdv fails check_read_only_ext specifically on Condition (iii) blocking
    h2 = rat_ref.build_harness2_system()
    adv = h2.mod_of(4)
    assert rat_ref.check_well_formed_desc(adv.desc) is True
    assert rat_ref.check_read_only_ext(h2, [], 4, [], rat_ref.val_of_true([2])) is False

    # Removing only the Condition (iii) blocking non_exec_law makes it a valid read_only extension
    unblocked_adv = rat_ref.TheoryModule(
        id=4,
        desc=rat_ref.ActionDesc(
            sig=adv.desc.sig,
            static_laws=adv.desc.static_laws,
            dynamic_laws=adv.desc.dynamic_laws,
            non_exec_laws=(),
        ),
        init_fn=adv.init_fn,
    )
    h2_unblocked = rat_ref.RATSystem(
        core=h2.core,
        modules=h2.modules,
        mod_of=lambda mid: unblocked_adv if mid == 4 else h2.mod_of(mid),
    )
    assert rat_ref.check_read_only_ext(h2_unblocked, [], 4, [], rat_ref.val_of_true([2])) is True


def test_cyclic_and_incomplete_init_extensions_rejected() -> None:
    h2 = rat_ref.build_harness2_system()
    s0 = rat_ref.val_of_true([2])

    # 1. Private cyclic module (50 <-> 51): MUST be rejected by both independent and read_only
    priv_cyclic = rat_ref.TheoryModule(
        id=5,
        desc=rat_ref.ActionDesc(
            sig=rat_ref.Signature(basic_fluents=(), defined_fluents=(50, 51), actions=()),
            static_laws=(
                rat_ref.StaticLaw(rat_ref.Head.of_lit(rat_ref.Lit(50, True)), rat_ref.Formula.atom(51)),
                rat_ref.StaticLaw(rat_ref.Head.of_lit(rat_ref.Lit(50, False)), rat_ref.Formula.neg(rat_ref.Formula.atom(51))),
                rat_ref.StaticLaw(rat_ref.Head.of_lit(rat_ref.Lit(51, True)), rat_ref.Formula.atom(50)),
                rat_ref.StaticLaw(rat_ref.Head.of_lit(rat_ref.Lit(51, False)), rat_ref.Formula.neg(rat_ref.Formula.atom(50))),
            ),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        init_fn=lambda _: [[]],
    )
    # 2. Shared-interface cyclic module (reads gpuLocked=0, defines 50 <-> 51): MUST be rejected
    shared_cyclic = rat_ref.TheoryModule(
        id=6,
        desc=rat_ref.ActionDesc(
            sig=rat_ref.Signature(basic_fluents=(0,), defined_fluents=(50, 51), actions=()),
            static_laws=(
                rat_ref.StaticLaw(
                    rat_ref.Head.of_lit(rat_ref.Lit(50, True)),
                    rat_ref.Formula.conj(rat_ref.Formula.atom(51), rat_ref.Formula.neg(rat_ref.Formula.atom(0))),
                ),
                rat_ref.StaticLaw(
                    rat_ref.Head.of_lit(rat_ref.Lit(50, False)),
                    rat_ref.Formula.disj(rat_ref.Formula.neg(rat_ref.Formula.atom(51)), rat_ref.Formula.atom(0)),
                ),
                rat_ref.StaticLaw(rat_ref.Head.of_lit(rat_ref.Lit(51, True)), rat_ref.Formula.atom(50)),
                rat_ref.StaticLaw(rat_ref.Head.of_lit(rat_ref.Lit(51, False)), rat_ref.Formula.neg(rat_ref.Formula.atom(50))),
            ),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        init_fn=lambda _: [[]],
    )
    # 3. Incomplete initializer violating CompleteLitList on private basic fluent 60
    bad_init = rat_ref.TheoryModule(
        id=7,
        desc=rat_ref.ActionDesc(
            sig=rat_ref.Signature(basic_fluents=(0, 60), defined_fluents=(), actions=()),
            static_laws=(),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        init_fn=lambda _: [[]],
    )
    mods = {5: priv_cyclic, 6: shared_cyclic, 7: bad_init}
    probe_sys = rat_ref.RATSystem(core=h2.core, modules=(5, 6, 7), mod_of=lambda mid: mods[mid])

    for q_ord in ([50, 51], [51, 50], []):
        assert rat_ref.check_independent_ext(probe_sys, [], 5, s0) is False
        assert rat_ref.check_read_only_ext(probe_sys, [], 5, q_ord, s0) is False
        assert rat_ref.check_rat_extension(probe_sys, [], 5, q_ord, s0) == "rejected"
        assert rat_ref.check_independent_ext(probe_sys, [], 6, s0) is False
        assert rat_ref.check_read_only_ext(probe_sys, [], 6, q_ord, s0) is False
        assert rat_ref.check_rat_extension(probe_sys, [], 6, q_ord, s0) == "rejected"

    assert rat_ref.check_read_only_ext(probe_sys, [], 7, [], s0) is False
    assert rat_ref.check_rat_extension(probe_sys, [], 7, [], s0) == "rejected"


def test_verify_parity_no_write(tmp_path: Path) -> None:
    out_file = tmp_path / "should_not_exist.json"
    rc = verify_parity_main(["--strict", "--no-write", "--write", str(out_file)])
    assert rc == 0
    assert not out_file.exists()


# ---------------------------------------------------------------------------
# 4. Governance, Pins, Dual-TCB, Comparator & Text Hygiene
# ---------------------------------------------------------------------------


def test_vendor_pin_and_comparator_integrity() -> None:
    vendor = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    raw = vendor.read_bytes()
    assert b"\r\n" not in raw
    assert len(raw) == 225993
    assert hashlib.sha256(raw).hexdigest() == "81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc"

    comp = REPO_ROOT / "comparator.json"
    mirror = REPO_ROOT / "comparator" / "actioncert.json"
    assert comp.is_file() and mirror.is_file()
    assert comp.read_bytes() == mirror.read_bytes()
    data = json.loads(comp.read_text(encoding="utf-8"))
    assert data["permitted_axioms"] == ["propext"]
    assert data["enable_nanoda"] is True
    assert data["lake_dir"] == "lean"
    assert len(data["theorem_names"]) == 39


def test_dual_tcb_and_18_hard_negative_self_tests() -> None:
    rep = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert rep["passed"] is True
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["strata_4_project_owned"]["tier1_ratio"] <= 0.05
    assert rep["lean_holes_count"] == 0
    assert rep["python_violations_count"] == 0

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["passed_cases"] == 18 and st["total_cases"] == 18


@pytest.mark.parametrize(
    "rel_path",
    [
        "lean/lean-toolchain",
        "lean/lakefile.toml",
        "lean/ActionCert/Spec/SecuritySpec.lean",
        "lean/Challenge.lean",
        "lean/VerifyAxioms.lean",
        "python/rat_ref.py",
        "python/verify_parity.py",
        "scripts/trust_audit.py",
        "scripts/build_comparator.py",
        "scripts/verify_all.py",
    ],
)
def test_lf_hygiene_and_no_root_toolchain(rel_path: str) -> None:
    assert not (REPO_ROOT / "lean-toolchain").exists()
    raw = (REPO_ROOT / rel_path).read_bytes()
    assert b"\r\n" not in raw
