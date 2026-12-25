# Independent Adversarial Deep Review — `actioncert-frontier` (`v1.0.1` Pre-Mint)

## Executive Summary & Scope Audited

Conducted a strictly blind, read-only, independent adversarial Deep Review of `actioncert-frontier` targeting local pre-mint release `v1.0.1` (Pure-`Init` Lean `4.37.0` formalization and zero-dependency Python reference evaluator of Reconfigurable Action Theories, Jianmin Ji, `arXiv:2611.12300`, Concept DOI `10.5281/zenodo.25635929`). Every verification claim was checked directly against files on disk using independent Lean (`lake env lean --stdin`), Python parity/AST/hash checks, `scripts/verify_all.py --strict --skip-lean-build --no-write`, `python/verify_parity.py --strict --no-write`, `scripts/trust_audit.py --self-test`, `pytest python/tests/ -v -p no:cacheprovider`, and `ruff check --no-cache python/ scripts/`.

**Overall Result:** **0 High**, **0 Medium**, **4 Low** in-repo observations. All 6 audit areas pass independently with bit-for-bit integrity across proofs, executable checkers, golden vectors, Dual-TCB accounting, metadata, and `SHA256SUMS.txt`.

---

## Findings by Area (Items 1–6)

### 1. Tier-1 Specification Wiring & Comparator Integrity — **PASS**
- **Zero orphaned Tier-1 predicates (`11/11` wired):** Every `def` in `lean/ActionCert/Spec/SecuritySpec.lean` is directly referenced outside `SecuritySpec.lean`: `AgreeOn` (66 refs), `SameElems` (67), `FixedModuleEquivSpec` (2; `prop1_satisfies_spec`), `UniqueClosureSpec` (8; `prop2_acyclic_closure_unique`, `thm3_*`), `UniqueSuccessorSpec` (2; `prop3_acyclic_unique_successor`), `ProjectionPreservedSpec` (6; `thm1_part1`, `thm1_part2`, `thm2_part1`), `LoadOrderCommutesSpec` (3; `thm3_satisfies_spec`), `CausalTranslationBijectionSpec` (5; `thm5_satisfies_spec`), `ReachableInvariantSpec` (3; `rat_inv_holds_all_reachable`, `rat_admissible_all_reachable`), `PairwiseNonInterferenceSpec` (2; `checkPrivateBasicPairwiseDisjoint_sound`, `checkSignaturesCompatible_sound`), `WireJsonLfSafeSpec` (4; `actioncert_wire_json_lf_hygiene`, `actioncert_frontier_complete_pack`).
- **Non-trivial, non-circular spec theorems:**
  - `ActionCert.Commutativity.thm3_satisfies_spec` instantiates `LoadOrderCommutesSpec` over `F[(K ++ [m]) ++ [n]]` via `thm3_load_order_commutativity` (symmetric `post_load_two_characterization` + explicit `overrideOn` nonemptiness witness).
  - `ActionCert.CausalTranslation.thm5_satisfies_spec` instantiates `CausalTranslationBijectionSpec` linking independent `IsRATExecutionTrace`, `GammaIsCE`, and `DecodesTrace` via constructive `finite_choice_lits` (zero `Classical.choice`, zero `Quot.sound`) and `ratStep_congr_equiv` / `thm5_gamma_ce_implies_rat_execution`.
- **Axiom pins & byte-identical comparators:** Both theorems are pinned in `lean/VerifyAxioms.lean` (`133/133` project public theorems = `68 []` + `65 [propext]`, 1:1 with all public `theorem` declarations in `lean/ActionCert/`) and `lean/Challenge.lean` (`28` anonymous `example`s, `39` `#guard_msgs` pins = `6 []` + `33 [propext]`). `comparator.json` and `comparator/actioncert.json` are byte-identical, contain all `39` theorem names in order, match recomputed `comparator_hash` (`9c9bfe90bf1ba404b82652849f7625eb614d7f1d7ae0fa40e34e523b28423bd9`), and match all `16/16` recomputed `file_sha256` digests.

### 2. Non-Vacuity & Docstring Honesty — **PASS**
- **Concrete non-trivial inhabitants pinned in `lean/VerifyAxioms.lean`:**
  - `openhands_is_valid_rat_system : ValidRATSystem openHandsSys` (`[propext]`)
  - `h2_skill_ro_is_acyclic_static_order : IsAcyclicStaticOrder h2SkillROMod.desc [h2CanExec]` (`[propext]`)
  - `h2_load_skill_is_acyclic_step_order : IsAcyclicStepOrder ... [0, 1, 2, 3, 4]` (`[propext]`)
- **Zero docstring overclaims:**
  - `FixedAndUnique.lean` accurately scopes `evalAcyclicStep` / Prop. 3 to proved completeness (`prop3_evalAcyclicStep_complete`) and successor uniqueness (`prop3_acyclic_unique_successor`) without claiming unproved soundness.
  - `Preservation.lean` accurately scopes Thm. 2(ii) (`thm2_part2_readonly_load_nonempty_image`) to `ext_M(v, Y)` image inclusion and nonemptiness rather than reverse-inclusion equality.
  - `CausalTranslation.lean` accurately documents Cor. 3 / `GammaPlanIsCE` as the model-level existential predicate (`∃ α, α.length = h ∧ GammaIsCE R c0 α J`) corresponding to one chosen action per step.
  - `README.md`, `docs/REPORT.md`, and `formalization.yaml` reflect these exact scopes.

### 3. Harness Models & Extension Checker — **PASS**
- **Universal well-formedness:** Independent Lean `#eval` across all `27` core, module, and sharpness descriptions (`dsCoreDesc`, `dsPolicyDesc`, `piEchoSys`, `piPlanSys`, `piSearchSys`, `openHandsSys`, `harness2Sys` core + all 4 modules including `h2PolicyAdvMod`, `sec53PolicySystem`, `t4Cond3BlockingSystem`, `t5WitnessASystem`, `t5WitnessBSystem`, `cyclicStaticDesc`, `h2PrivateCyclicMod`, `h2SharedCyclicMod`) returned `true`, matching Python `test_all_harness_models_well_formed_and_h2_adv_blocks_cond3`.
- **Condition (iii) isolation on `h2PolicyAdv`:** Verified in both Lean (`lake env lean --stdin`) and Python that `h2PolicyAdvMod` passes `checkWellFormedDesc`, fails `checkReadOnlyExt`, and flips to `checkReadOnlyExt = true` when only its Condition (iii) blocking law (`nonExecLaws`) is removed.
- **1:1 Lean/Python checker equivalence & cycle rejection:** Line-by-line audit plus a 7-case differential probe (self-loop, 2-level stratified order valid vs. reversed, missing init, conflicting init `[⟨60, true⟩, ⟨60, false⟩]`, out-of-domain init) confirmed exact Lean/Python agreement for `checkReadOnlyExt` (`check_read_only_ext`: syntactic stratification + `CompleteLitList` + compatibility + Condition iii) and `checkIndependentExt` (`check_independent_ext`: Kahn topological cycle rejection + `CompleteLitList` + disjointness). Both `cyclic_extensions_rejected_certified` (Lean) and `test_cyclic_and_incomplete_init_extensions_rejected` (Python) reject private (`50 <-> 51`) and shared-interface (`0` + `50 <-> 51`) cyclic modules. `SECURITY.md` accurately states the fail-closed posture.

### 4. Golden-Vector & Witness Parity — **PASS**
- **Witness B (`t5WitnessBSystem`):** Defines `Action.ord 0` (`connect`) and dynamic law `⟨⟨0, true⟩, Formula.top, Action.ord 0, Formula.top⟩` identically in Lean and Python; `t5_13_witB_connect_sets_true` has `step_valid = true`, followed by unload (`t5_14`, `true`), reset-to-false reload (`t5_15`, `true`), and non-restoration (`t5_16`, `false`).
- **Witness A (`t5WitnessASystem`) & `neg_07`:** `t5_07_witA_load0_ok` (`[] -> [0]`, `trues = [] -> []`, `init_y = [⟨0, false⟩]`, `step_valid = true`) chains cleanly into `t5_08_witA_load0_then_load1_ok` (`[0] -> [0, 1]`, `trues = [] -> [0]`, `step_valid = true`), mirrored in `python/tests/test_actioncert_parity.py::test_t5_commutativity_and_witnesses_a_b`. `lean/neg/neg_07_t5_missing_hyp4_commutes.lean` supplies the genuine initializer `[⟨0, false⟩]` and fails (`rc = 1`) via genuine `decide` refutation.
- **Exact parity & `--no-write`:** `python -B python/verify_parity.py --strict --no-write` passed `128/128` (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`), `artifacts/parity_receipt.json` matches live evaluation identically, live `EmitGoldenVectors` matches `artifacts/golden_vectors.json` SHA-256 (`410c062a6fd0612b0449c3e0393c8db335ba78fd0a5aa6afb29a0f2098916d62`), and `test_verify_parity_no_write` verifies zero file emission under `--no-write`.

### 5. Dual-TCB Scanner Hardening — **PASS**
- **Scanner audit & adversarial probing (`scripts/trust_audit.py`):** Audited the state-machine Lean lexer (`_scan_lean`) and Python `ast.parse` security visitor (`_scan_python_ast_violations`). Built-in self-tests pass `18/18`; an additional 26-case adversarial battery (nested `s!"..."`, `f!"..."`, `m!"..."`, `<ident>!"`, `r#"\"#`, `r##"a "# b"##`, comments inside `{...}`, escaped `\{`, `axiom`, `unsafe`, `implemented_by`, `extern`, multiline `eval`, `from os import system`, `import os as o; o.system`, `builtins.eval`, `ctypes`, `f = eval`, `from os import *`, `**{"shell": True}`, `shell=flag`, `getattr(..., "eval")`, plus benign controls) scored `26/26`.
- **`0`-LOC delta & Anti-Goodhart enforcement:** Live `scan_trust_boundary` matches `artifacts/trust_boundary_report.json` identically (`37` Tier-1 / `10,714` project-owned = `0.3453% <= 5.00%`; `anti_goodhart_vendor_excluded = true`; `4,109` vendored canon LOC excluded from denominator; `14,823` full-repo LOC = `0.2496%`). Reconciliation against `artifacts/rc_trust_boundary_receipt.json` yields exact `0`-LOC delta (`total = 14,823`, `lean = 12,309`, `python = 2,514`, `files = 19`, `boundary_loc = 0`, `sorry_count = 0`).

### 6. Cross-File Consistency, Citation Audit, Paranoid Receipt & `SHA256SUMS.txt` — **PASS**
- **Cross-file metadata & metrics:** Version `1.0.1`, date `2026-12-25`, Concept DOI `10.5281/zenodo.25635929`, arXiv venue `arXiv:2611.12300` (`0` stale `"Artificial Intelligence"` occurrences repo-wide), Dual-TCB counts (`37 / 1,104 / 7,059 / 2,514 = 10,714`; `+ 4,109 = 14,823`), theorem counts (`133` project public = `68 []` + `65 [propext]`; `+ 254` vendored canon = `387`; `39` Challenge pins = `6 []` + `33 [propext]`; `28` examples), and `27/27` `formalization.yaml` `main_results` declarations are fully consistent across `README.md`, `docs/REPORT.md`, `docs/TRUSTED_BASE.md`, `formalization.yaml`, `llms.txt`, `CITATION.cff`, `codemeta.json`, `.zenodo.json`, `pyproject.toml`, `lean/lakefile.toml`, and `assets/hero-{dark,light}.svg`.
- **Paranoid receipt (`artifacts/paranoid_audit_receipt.json`):** `5/5` kernels passed (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) across `39` theorems, `sha256_verified = true` (`63` files), `ux_clean = true`, `lean_lexical_clean = true`, `palomar_ready = true`; the only recorded violations are the expected pre-mint external `registry.ts` `v1.0.0` sync diffs.
- **Citation audit (`artifacts/citation_audit_summary.json`):** `status = "PASS"`, `version = "1.0.1"`, `ref-1` `CORRECT` (`arXiv`, `2611.12300`), `ref-2` `SKIPPED` (non-paper software reference), `107` claims checked (`73` supported, `0` contradicted, `3` inconclusive, `31` no_fulltext_software).
- **Integrity, hygiene & test gates:**
  - `SHA256SUMS.txt`: `63/63` exact SHA-256 matches, `0` mismatches, `0` missing non-ignored repo files, `0` stale entries.
  - `llms.txt`: `2,263 B` (`<= 2,560 B`); `README.md`: `9,177 B` (matching paranoid receipt).
  - Hygiene: `0` UTF-8 BOMs, `0` CRLF files, `0` root `lean-toolchain`, `0` host-path/username leaks, `0` forbidden labels.
  - Live gates: `scripts/verify_all.py --strict --skip-lean-build --no-write` `ok = true` (including `12/12` genuine `lean/neg/neg_*.lean` `rc = 1` refutations), `pytest python/tests/ -v -p no:cacheprovider` `26/26 passed`, `ruff check --no-cache python/ scripts/` `0` diagnostics.

---

## Defect Register

| ID | Severity | Location | Finding | Release Impact |
| :---: | :---: | :--- | :--- | :--- |
| **LOW-01** | Low | `lean/ActionCert/CausalTranslation.lean` (L765) | `IsCanonicalRATTrace` is an unused helper definition (`1` occurrence across `lean/`) superseded by `IsRATExecutionTrace` in `thm5_satisfies_spec`. | None (dead helper; zero soundness/axiom/TCB impact). |
| **LOW-02** | Low | `scripts/trust_audit.py` (L532–L575) | Inline numbering comments in `run_hard_negative_self_tests()` duplicate `# 7.` and skip `# 16.` (`1..7, 7, 8..15, 17, 18`); all `18/18` distinct test cases run and match `docs/TRUSTED_BASE.md`. | None (cosmetic comment numbering only). |
| **LOW-03** | Low | `scripts/trust_audit.py` (L51–L59) | `_scan_python_ast_violations` blocks `pickle.loads` and literal `**{"shell": ...}` unpacking, but does not flag `pickle.load` (singular) or indirect variable-dict `**kw` unpacking. Neither pattern exists in the repo (`0` violations). | None (informational static-linter boundary). |
| **LOW-04** | Low | `python/__pycache__/`, `python/tests/__pycache__/`, `scripts/__pycache__/` | Four gitignored `.pyc` files exist locally on disk (untracked and excluded from `SHA256SUMS.txt`). | None (local untracked bytecode; clean in git). |

*(0 High defects; 0 Medium defects.)*

VERDICT: PASS
