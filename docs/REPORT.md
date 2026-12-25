# ActionCert Technical Verification Report (`arXiv:2611.12300`)

**Repository:** `actioncert-frontier` (`v1.0.1`, `2026-12-25`) · **Toolchain:** `leanprover/lean4:v4.37.0` (Pure-`Init`, `0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly `<= {propext}`) · **Hardware:** `0 B` GPU.

---

## 1. Executive Summary

`ActionCert` provides a machine-checked Pure-`Init` Lean `4.37.0` formalization and independent stdlib-only Python reference evaluator for **Reconfigurable Action Theories (RAT)** from Jianmin Ji (*"Reconfigurable Action Theories: A Formal Foundation for Dynamically Composable Agent Harnesses"*, `arXiv:2611.12300`, arXiv, 2026, DOI: [`10.48550/arXiv.2611.12300`](https://doi.org/10.48550/arXiv.2611.12300)) [1].

- **Complete Six-Theorem Tower (`T1`–`T6`) & Zero Orphaned Tier-1 Specs:** Formalizes Propositions 1–3, Corollary 1, Definition 5, Lemma 1, Theorems 1–3, Definition 6, Theorem 5, and Corollaries 2–3 in **133 audited project-owned public theorems** (`68` zero-axiom `[]`, `65` `[propext]` only; plus `254` verbatim vendored `ConstellationCore v1.5.0` theorems [2] = `387` public theorems total). Every Tier-1 specification predicate in `SecuritySpec.lean`—including `LoadOrderCommutesSpec` (`thm3_satisfies_spec`) and `CausalTranslationBijectionSpec` (`thm5_satisfies_spec`)—is directly instantiated by certified theorems, alongside concrete non-vacuity inhabitants (`openhands_is_valid_rat_system`, `h2_skill_ro_is_acyclic_static_order`, `h2_load_skill_is_acyclic_step_order`).
- **Constructive Zero-`Quot.sound` Representation:** State valuations `Fluent → Bool` are compared pointwise via `AgreeOn dom u v` and `SameElems xs ys`, eliminating functional extensionality (`Quot.sound`) and classical choice (`Classical.choice`) across the entire tower.
- **Sharpness Counterexamples:** Every major theorem is paired with a kernel-checked sharpness counterexample proving its side-conditions are non-redundant: reconfiguring `load(0)` breaking fixed-`K` equivalence (`T1`), cyclic static dependency `a ↔ b` admitting two distinct closures (`T2`), Section 5.3 shared-policy constraint `caused ⊥ if taskDone` collapsing `load(P)` to zero successors (`T3`), Condition (iii) blocking law `nonexecutable finishTask if reg` breaking core transition preservation (`T4`), Section 5.5 **Witness A** (missing Hypothesis iv breaking load commutativity) and **Witness B** (`unload(M); load(M)` failing to restore removed private state) (`T5`), and dropped `vis(f)` inertia guards leaking phantom state (`T6`).
- **Four Executable Agent Harnesses & Hardened Extension Gate:** Certifies all three Section 7.1 case studies (**DeepSeek** Table 1 full 7-stage policy plugin, **Pi** echo/plan/MCP search workflows, **OpenHands** independent extension and report retention) plus **Connectome Harness2** (`gpu_locked`, `dirty_repo`, `holdout_sealed`, `skill_ro`, `audit_indep`, `cache_indep`, and well-formed adversarial `policy_adv` rejected specifically on Condition (iii) blocking). Every harness module satisfies `checkWellFormedDesc = true`, and `checkRatExtension` enforces polynomial-time syntactic stratification (`Fl(ψ) ⊆ F0 ∪ P ∪ qOrd.take i`), `CompleteLitList` initialization, and Kahn static-dependency acyclicity (rejecting private `50 ↔ 51` and shared-interface cyclic modules).
- **1:1 Lean-to-Python Golden Parity:** `lean/EmitGoldenVectors.lean` emits **128 balanced golden vectors** (`16` per family across `8` families, including Witness B `connect` and chained Witness A `t5_07`/`t5_08` from `trues = []`) using `ConstellationCore.WireJson`. Independent Python `python/rat_ref.py` matches `128/128` vectors bit-for-bit (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).
- **5/5 Palomar Multi-Kernel Replay:** `lean/Challenge.lean` restates `28` anonymous headline `example`s and pins `39` `#guard_msgs` axiom ceilings (`6 []`, `33 [propext]`), independently replayed across `con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, and `nanoda_bin`.

---

## 2. Theorem-by-Theorem Certification Map

| ID | Paper Reference (`arXiv:2611.12300`) | Primary Lean Declarations | Axiom Ceiling |
| :---: | :--- | :--- | :---: |
| **T1** | Prop. 1 & Cor. 1 (Sec. 5.1) | `prop1_fixed_module_equiv`, `prop1_satisfies_spec`, `cor1_fixed_module_trace_equiv`, `t1_reconf_breaks_fixed_K_witness` | `[propext]` / `[]` |
| **T2** | Props. 2 & 3 (Sec. 5.2) | `prop2_acyclic_closure_unique`, `evalAcyclicStep`, `prop3_evalAcyclicStep_complete`, `prop3_acyclic_unique_successor`, `t2_cyclic_static_two_closures_witness` | `[]` / `[propext]` |
| **T3** | Def. 5, Lem. 1, Thm. 1 (Sec. 5.3) | `lem1_independent_closure_product`, `thm1_part1_independent_load_projection`, `thm1_part2_independent_action_projection`, `t3_sec53_shared_policy_counterexample` | `[propext]` |
| **T4** | Thm. 2 (Sec. 5.4) | `extM`, `thm2_part1_extM_admissible`, `thm2_part1_readonly_action_projection`, `thm2_part2_readonly_load_nonempty_image` (image inclusion & nonemptiness), `t4_cond3_blocking_violation_counterexample` | `[propext]` |
| **T5** | Thm. 3 (Sec. 5.5) | `post_load_two_characterization`, `thm3_load_order_commutativity`, `thm3_satisfies_spec` (`LoadOrderCommutesSpec`), `t5_witnessA_missing_hyp4_noncommutativity`, `t5_witnessB_unload_reload_non_restoration` | `[propext]` |
| **T6** | Def. 6, Thm. 5, Cors. 2–3 (Sec. 6) | `gammaStepFluentRules_iff_singleStep`, `thm5_gamma_ce_implies_rat_execution`, `thm5_rat_execution_implies_gamma_ce`, `thm5_rat_causal_translation_bijection`, `thm5_satisfies_spec` (`CausalTranslationBijectionSpec`), `cor2_fixed_module_translation`, `cor3_bounded_planning_encoding` (model-level `GammaPlanIsCE` decoding), `t6_dropped_vis_phantom_inertia_counterexample` | `[propext]` |
| **H1–H4** | Sec. 7.1 + Connectome Harness2 | `deepseek_table1_full_7stage_certified`, `pi_echo_disable_enable_certified`, `pi_plan_mode_blocks_until_exit_certified`, `pi_mcp_search_lifecycle_certified`, `openhands_extra_is_independent_ext`, `openhands_unload_retains_report_and_reload_resets_certified`, `openhands_is_valid_rat_system`, `h2_skill_ro_is_acyclic_static_order`, `h2_load_skill_is_acyclic_step_order`, `harness2_skill_ro_is_readonly_ext`, `harness2_audit_cache_jointly_independent`, `harness2_extension_checker_certified`, `cyclic_extensions_rejected_certified` | `[]` / `[propext]` |

---

## 3. ConstellationCore v1.5.0 Canon Reuse

`ActionCert` vendors `ConstellationCoreSingle.lean` (`v1.5.0`, commit `a48bb7a7f45f06b4008528ef8910ff870c16e7d2`, LF SHA-256 `81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`) verbatim under `lean/Vendor/` [2] and consumes four pillars (`16` verified canon references, `0` duplicate candidates under `rc trust-audit reuse-audit --require-core-pin --strict`):

1. **`ConstellationCore.CertComb` (`7` refs):** Boolean list certificate combinators (`checkAll`, `checkAll_sound`) backing `isCE`, `checkWellFormedDesc`, `checkNoBasicStaticHeads`, and `checkRatExtension`.
2. **`ConstellationCore.PairwiseWitness` (`3` refs):** All-pairs distinctness and disjointness (`checkAllNatPairs`, `checkAllNatPairs_sound`) certifying `NoDupFluents`, `checkPrivateBasicPairwiseDisjoint`, `checkSignaturesCompatible`, and DeepSeek's 7-atom content mutex.
3. **`ConstellationCore.Protocol` (`3` refs):** Transition-system reachability invariance (`TransSys`, `inv_holds_all_reachable`, `EpochMono`, `epoch_mono_reachable`) certifying `rat_admissible_all_reachable` and `rat_no_unload_no_module_count_rollback`.
4. **`ConstellationCore.WireJson` (`3` refs):** Deterministic LF-safe JSON serialization (`jObj`, `jField`, `jArr`, `jStr`, `jNat`, `jBool`, `jNatList`, `escapeJsonChars_noRawCrLf`) powering `lean/EmitGoldenVectors.lean` and `actioncert_wire_json_lf_hygiene`.

---

## 4. Golden-Vector Parity & Negative Controls

- **Golden Vectors (`artifacts/golden_vectors.json`):** `128` vectors (`16` each across `T1_fixed_module`, `T2_acyclic_unique`, `T3_independent_ext`, `T4_readonly_ext`, `T5_commutativity`, `T6_causal_translation`, `H123_paper_harnesses`, `H4_connectome_harness2`), LF SHA-256 `410c062a6fd0612b0449c3e0393c8db335ba78fd0a5aa6afb29a0f2098916d62`. `python/verify_parity.py --strict` verifies `128/128` exact matches (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).
- **Negative Kernel Controls (`lean/neg/neg_01..12.lean`):** All `12/12` intentionally invalid Lean proofs fail under `-DwarningAsError=true -Dwarn.sorry=true` with `rc = 1` for their exact target kernel refutation (`sorry` error, `#guard_msgs` forged-axiom mismatch, or `decide` refutation of false T1–T6 / DeepSeek / OpenHands / Harness2 claims, including `neg_07` using genuine Witness A initializer `[⟨0, false⟩]`) and zero missing-import errors.

---

## 5. References

1. Jianmin Ji (2026). *"Reconfigurable Action Theories: A Formal Foundation for Dynamically Composable Agent Harnesses."* arXiv preprint `arXiv:2611.12300`. DOI: `10.48550/arXiv.2611.12300`. URL: https://arxiv.org/abs/2611.12300
2. Jordan D. Endres (2026). *"ConstellationCore v1.5.0: Shared Pure-Init Lean 4 Verification Canon."* Zenodo. DOI: `10.5281/zenodo.25448872`. URL: https://doi.org/10.5281/zenodo.25448872

---

**Attribution & Non-Affiliation:** Independent personal research by Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID `0009-0007-1081-324X` · `https://jordanendres.com`) with AI assistance from Gemini 4 Neon (XHigh); not affiliated with, endorsed by, or sponsored by USTC, Jianmin Ji, DeepSeek, OpenHands, Pi, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
