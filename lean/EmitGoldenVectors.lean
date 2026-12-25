/-
ActionCert — Deterministic Lean-to-Python Golden Vector Generator (128 Balanced Vectors)
Consumes vendored `ConstellationCore.WireJson` (`jObj`, `jField`, `jArr`, `jStr`, `jNat`, `jBool`, `jNatList`)
and evaluates the verified RAT semantics, extension checker, and 4 harness models across 8 families (16 each).
Pure-Init Lean 4.37.0 | ZERO Mathlib | Single trailing LF | Honors `--stdout` & `[outPath]`.
-/
import ActionCert

open ConstellationCore.WireJson
open ActionCert.Syntax
open ActionCert.Semantics
open ActionCert.FixedAndUnique
open ActionCert.Preservation
open ActionCert.Commutativity
open ActionCert.CausalTranslation
open ActionCert.HarnessModels

private def actTag : Action → String
  | Action.ord id => s!"ord:{id}"
  | Action.load m => s!"load:{m}"
  | Action.unload m => s!"unload:{m}"

private def verdictStr : ExtensionVerdict → String
  | ExtensionVerdict.independent => "independent"
  | ExtensionVerdict.readOnly => "read_only"
  | ExtensionVerdict.rejected => "rejected"

private def verdictCode : ExtensionVerdict → Nat
  | ExtensionVerdict.independent => 2
  | ExtensionVerdict.readOnly => 1
  | ExtensionVerdict.rejected => 0

private def litsToJson (ys : List Lit) : String :=
  jArr (ys.map (fun l => jObj [jField "fluent" (jNat l.fluent), jField "pos" (jBool l.pos)]))

/-- Bitmask of true fluents in `dom` under valuation `v`, giving exact non-constant numeric targets. -/
private def stateMask (dom : List Fluent) (v : Valuation) : Nat :=
  dom.foldl (fun acc f => if v f then acc + (2 ^ f) else acc) 0

private def trueFluentsOf (dom : List Fluent) (v : Valuation) : List Fluent :=
  dom.filter v

private def stepVec (id family sysName : String) (R : RATSystem)
    (active : List ModId) (trues : List Fluent) (a : Action)
    (nextActive : List ModId) (nextTrues : List Fluent) (initY : List Lit) : String :=
  let s := valOfTrue trues
  let s' := valOfTrue nextTrues
  let D := activeDesc R active
  let D' := activeDesc R nextActive
  let adm := isAdmissibleDescBool D s
  let ena := isEnabledRAT R active a s
  let stepOk := ratStepBool R ⟨active, s⟩ a ⟨nextActive, s'⟩ initY
  let expectedNextK := nextModules active a
  let score := (if adm then 1 else 0) + (if ena then 2 else 0) + (if stepOk then 4 else 0) +
               8 * (stateMask D'.sig.allFluents s' % 64) + 512 * expectedNextK.length
  jObj
    [ jField "id" (jStr id)
    , jField "family" (jStr family)
    , jField "kind" (jStr "rat_step")
    , jField "system" (jStr sysName)
    , jField "active" (jNatList active)
    , jField "trues" (jNatList trues)
    , jField "action" (jStr (actTag a))
    , jField "next_active" (jNatList nextActive)
    , jField "next_trues" (jNatList nextTrues)
    , jField "init_y" (litsToJson initY)
    , jField "admissible" (jBool adm)
    , jField "enabled" (jBool ena)
    , jField "step_valid" (jBool stepOk)
    , jField "computed_next_active" (jNatList expectedNextK)
    , jField "outcome_score" (jNat score)
    ]

/-! ### Family 1: T1 Fixed-Module Equivalence vs Reconfiguration (16 vectors) -/

private def t1Vectors : List String :=
  [ stepVec "t1_01_oh_core_create" "T1_fixed_module" "openhands" openHandsSys [] [] ohCreateReport [] [ohReportExists] []
  , stepVec "t1_02_oh_core_record_ok" "T1_fixed_module" "openhands" openHandsSys [] [ohReportExists] ohRecordResult [] [ohReportExists, ohReportHasResult] []
  , stepVec "t1_03_oh_core_record_blocked" "T1_fixed_module" "openhands" openHandsSys [] [] ohRecordResult [] [ohReportHasResult] []
  , stepVec "t1_04_oh_core_extra_unloaded" "T1_fixed_module" "openhands" openHandsSys [] [ohReportExists] ohExtra21 [] [ohReportExists, ohResultReturned] []
  , stepVec "t1_05_oh_load_reconf" "T1_fixed_module" "openhands" openHandsSys [] [ohReportExists] (Action.load ohExtraMod) [ohExtraMod] [ohReportExists] [⟨ohResultReturned, false⟩]
  , stepVec "t1_06_oh_load_dup_blocked" "T1_fixed_module" "openhands" openHandsSys [ohExtraMod] [ohReportExists] (Action.load ohExtraMod) [ohExtraMod] [ohReportExists] []
  , stepVec "t1_07_oh_fixed_k_extra21" "T1_fixed_module" "openhands" openHandsSys [ohExtraMod] [ohReportExists] ohExtra21 [ohExtraMod] [ohReportExists, ohResultReturned] []
  , stepVec "t1_08_oh_fixed_k_record" "T1_fixed_module" "openhands" openHandsSys [ohExtraMod] [ohReportExists, ohResultReturned] ohRecordResult [ohExtraMod] [ohReportExists, ohReportHasResult, ohResultReturned] []
  , stepVec "t1_09_oh_unload_reconf" "T1_fixed_module" "openhands" openHandsSys [ohExtraMod] [ohReportExists, ohReportHasResult, ohResultReturned] (Action.unload ohExtraMod) [] [ohReportExists, ohReportHasResult] []
  , stepVec "t1_10_oh_unload_absent_blocked" "T1_fixed_module" "openhands" openHandsSys [] [ohReportExists] (Action.unload ohExtraMod) [] [ohReportExists] []
  , stepVec "t1_11_h2_core_cpu_check" "T1_fixed_module" "harness2" harness2Sys [] [h2DirtyRepo] h2RunCpuCheck [] [] []
  , stepVec "t1_12_h2_core_commit_ok" "T1_fixed_module" "harness2" harness2Sys [] [] h2CommitLocal [] [h2HoldoutSealed] []
  , stepVec "t1_13_h2_core_commit_dirty_blocked" "T1_fixed_module" "harness2" harness2Sys [] [h2DirtyRepo] h2CommitLocal [] [h2DirtyRepo, h2HoldoutSealed] []
  , stepVec "t1_14_h2_fixed_k_audit_log" "T1_fixed_module" "harness2" harness2Sys [h2AuditIndep] [h2HoldoutSealed] h2LogAudit [h2AuditIndep] [h2HoldoutSealed, h2AuditLogged] []
  , stepVec "t1_15_h2_fixed_k_cache_warm" "T1_fixed_module" "harness2" harness2Sys [h2CacheIndep] [h2HoldoutSealed] h2WarmCache [h2CacheIndep] [h2HoldoutSealed, h2CacheWarm] []
  , stepVec "t1_16_h2_reconf_load_audit" "T1_fixed_module" "harness2" harness2Sys [] [h2HoldoutSealed] (Action.load h2AuditIndep) [h2AuditIndep] [h2HoldoutSealed] [⟨h2AuditLogged, false⟩]
  ]

/-! ### Family 2: T2 Acyclic Closure & Constructive Unique Successor vs Cyclic Sharpness (16 vectors) -/

private def acyclicVec (id : String) (trues : List Fluent) (a : Action) (initY : List Lit)
    (active nextActive : List ModId) (ord : List Fluent) : String :=
  let s := valOfTrue trues
  let D' := activeDesc harness2Sys nextActive
  let res := evalAcyclicStep harness2Sys active s a nextActive initY ord
  let hasSucc := res.isSome
  let outTrues := match res with | some v => trueFluentsOf D'.sig.allFluents v | none => []
  let outMask := match res with | some v => stateMask D'.sig.allFluents v | none => 0
  let score := (if hasSucc then 1 else 0) + 4 * outMask + 256 * nextActive.length
  jObj
    [ jField "id" (jStr id)
    , jField "family" (jStr "T2_acyclic_unique")
    , jField "kind" (jStr "acyclic_eval")
    , jField "system" (jStr "harness2")
    , jField "active" (jNatList active)
    , jField "trues" (jNatList trues)
    , jField "action" (jStr (actTag a))
    , jField "next_active" (jNatList nextActive)
    , jField "init_y" (litsToJson initY)
    , jField "ord" (jNatList ord)
    , jField "has_successor" (jBool hasSucc)
    , jField "next_trues" (jNatList outTrues)
    , jField "outcome_score" (jNat score)
    ]

private def cyclicVec (id : String) (trues : List Fluent) : String :=
  let s := valOfTrue trues
  let isCe := isCE cyclicStaticDesc.sig.allFluents (stateTheoryDesc cyclicStaticDesc s) s
  let m := stateMask cyclicStaticDesc.sig.allFluents s
  let score := (if isCe then 1 else 0) + 4 * m
  jObj
    [ jField "id" (jStr id)
    , jField "family" (jStr "T2_acyclic_unique")
    , jField "kind" (jStr "cyclic_closure")
    , jField "trues" (jNatList trues)
    , jField "is_ce" (jBool isCe)
    , jField "outcome_score" (jNat score)
    ]

private def h2SkillOrd : List Fluent := [h2GpuLocked, h2DirtyRepo, h2HoldoutSealed, h2SkillReady, h2CanExec]

private def t2Vectors : List String :=
  -- 12 acyclic evaluations via `evalAcyclicStep` across `skill_ro` guard states
  [ acyclicVec "t2_01_load_skill_gpu_free" [] (Action.load h2SkillRO) [⟨h2SkillReady, true⟩] [] [h2SkillRO] h2SkillOrd
  , acyclicVec "t2_02_load_skill_gpu_locked" [h2GpuLocked] (Action.load h2SkillRO) [⟨h2SkillReady, true⟩] [] [h2SkillRO] h2SkillOrd
  , acyclicVec "t2_03_load_skill_dirty_free" [h2DirtyRepo] (Action.load h2SkillRO) [⟨h2SkillReady, true⟩] [] [h2SkillRO] h2SkillOrd
  , acyclicVec "t2_04_load_skill_sealed_free" [h2HoldoutSealed] (Action.load h2SkillRO) [⟨h2SkillReady, true⟩] [] [h2SkillRO] h2SkillOrd
  , acyclicVec "t2_05_load_skill_all_guards" [h2GpuLocked, h2DirtyRepo, h2HoldoutSealed] (Action.load h2SkillRO) [⟨h2SkillReady, true⟩] [] [h2SkillRO] h2SkillOrd
  , acyclicVec "t2_06_load_skill_init_false" [] (Action.load h2SkillRO) [⟨h2SkillReady, false⟩] [] [h2SkillRO] h2SkillOrd
  , acyclicVec "t2_07_run_skill_free" [h2SkillReady, h2CanExec] h2RunSkill [] [h2SkillRO] [h2SkillRO] h2SkillOrd
  , acyclicVec "t2_08_cpu_check_with_skill" [h2DirtyRepo, h2SkillReady, h2CanExec] h2RunCpuCheck [] [h2SkillRO] [h2SkillRO] h2SkillOrd
  , acyclicVec "t2_09_commit_with_skill_free" [h2SkillReady, h2CanExec] h2CommitLocal [] [h2SkillRO] [h2SkillRO] h2SkillOrd
  , acyclicVec "t2_10_commit_with_skill_locked" [h2GpuLocked, h2SkillReady] h2CommitLocal [] [h2SkillRO] [h2SkillRO] h2SkillOrd
  , acyclicVec "t2_11_unload_skill_free" [h2HoldoutSealed, h2SkillReady, h2CanExec] (Action.unload h2SkillRO) [] [h2SkillRO] [] [h2GpuLocked, h2DirtyRepo, h2HoldoutSealed]
  , acyclicVec "t2_12_unload_skill_locked" [h2GpuLocked, h2HoldoutSealed, h2SkillReady] (Action.unload h2SkillRO) [] [h2SkillRO] [] [h2GpuLocked, h2DirtyRepo, h2HoldoutSealed]
  -- 4 exhaustive states of `cyclicStaticDesc` (`a <-> b`): (0,0) CE, (1,1) CE, (1,0) & (0,1) non-CE
  , cyclicVec "t2_13_cyclic_00_ce" []
  , cyclicVec "t2_14_cyclic_11_ce" [0, 1]
  , cyclicVec "t2_15_cyclic_10_not_ce" [0]
  , cyclicVec "t2_16_cyclic_01_not_ce" [1]
  ]

/-! ### Family 3: T3 Independent Extension & Sec. 5.3 Shared-Policy Blocker (16 vectors) -/

private def t3Vectors : List String :=
  -- 10 independent projection pairs (core vs extended) on OpenHands and Harness2
  [ stepVec "t3_01_oh_indep_load_empty" "T3_independent_ext" "openhands" openHandsSys [] [] (Action.load ohExtraMod) [ohExtraMod] [] [⟨ohResultReturned, false⟩]
  , stepVec "t3_02_oh_indep_load_rep" "T3_independent_ext" "openhands" openHandsSys [] [ohReportExists] (Action.load ohExtraMod) [ohExtraMod] [ohReportExists] [⟨ohResultReturned, false⟩]
  , stepVec "t3_03_oh_indep_create_under_m" "T3_independent_ext" "openhands" openHandsSys [ohExtraMod] [] ohCreateReport [ohExtraMod] [ohReportExists] []
  , stepVec "t3_04_oh_indep_record_under_m" "T3_independent_ext" "openhands" openHandsSys [ohExtraMod] [ohReportExists] ohRecordResult [ohExtraMod] [ohReportExists, ohReportHasResult] []
  , stepVec "t3_05_oh_indep_record_with_ret" "T3_independent_ext" "openhands" openHandsSys [ohExtraMod] [ohReportExists, ohResultReturned] ohRecordResult [ohExtraMod] [ohReportExists, ohReportHasResult, ohResultReturned] []
  , stepVec "t3_06_h2_indep_load_audit" "T3_independent_ext" "harness2" harness2Sys [] [h2DirtyRepo] (Action.load h2AuditIndep) [h2AuditIndep] [h2DirtyRepo] [⟨h2AuditLogged, false⟩]
  , stepVec "t3_07_h2_indep_cpu_under_audit" "T3_independent_ext" "harness2" harness2Sys [h2AuditIndep] [h2DirtyRepo, h2AuditLogged] h2RunCpuCheck [h2AuditIndep] [h2AuditLogged] []
  , stepVec "t3_08_h2_indep_commit_under_audit" "T3_independent_ext" "harness2" harness2Sys [h2AuditIndep] [h2AuditLogged] h2CommitLocal [h2AuditIndep] [h2HoldoutSealed, h2AuditLogged] []
  , stepVec "t3_09_h2_indep_load_cache" "T3_independent_ext" "harness2" harness2Sys [] [h2GpuLocked] (Action.load h2CacheIndep) [h2CacheIndep] [h2GpuLocked] [⟨h2CacheWarm, false⟩]
  , stepVec "t3_10_h2_indep_commit_under_cache" "T3_independent_ext" "harness2" harness2Sys [h2CacheIndep] [h2GpuLocked, h2CacheWarm] h2CommitLocal [h2CacheIndep] [h2GpuLocked, h2HoldoutSealed, h2CacheWarm] []
  -- 6 Sec. 5.3 shared-policy counterexample vectors (`sec53PolicySystem`)
  , stepVec "t3_11_sec53_load_false_ok" "T3_independent_ext" "sec53" sec53PolicySystem [] [] (Action.load 0) [0] [] []
  , stepVec "t3_12_sec53_load_true_to_true_fail" "T3_independent_ext" "sec53" sec53PolicySystem [] [0] (Action.load 0) [0] [0] []
  , stepVec "t3_13_sec53_load_true_to_false_fail" "T3_independent_ext" "sec53" sec53PolicySystem [] [0] (Action.load 0) [0] [] []
  , stepVec "t3_14_sec53_core_noop_true" "T3_independent_ext" "sec53" sec53PolicySystem [] [0] (Action.ord 0) [] [0] []
  , stepVec "t3_15_sec53_policy_noop_false" "T3_independent_ext" "sec53" sec53PolicySystem [0] [] (Action.ord 0) [0] [] []
  , stepVec "t3_16_sec53_policy_true_inadm" "T3_independent_ext" "sec53" sec53PolicySystem [0] [0] (Action.ord 0) [0] [0] []
  ]

/-! ### Family 4: T4 Read-Only Extension & Condition (iii) Blocking Violation (16 vectors) -/

private def roExtVec (id : String) (coreTrues : List Fluent) (initPos : Bool) : String :=
  let v := valOfTrue coreTrues
  let Y : List Lit := [⟨h2SkillReady, initPos⟩]
  let w := extM h2SkillROMod.desc [h2CanExec] v Y
  let dom := (activeDesc harness2Sys [h2SkillRO]).sig.allFluents
  let adm := isAdmissibleDescBool (activeDesc harness2Sys [h2SkillRO]) w
  let outTrues := trueFluentsOf dom w
  let score := (if adm then 1 else 0) + 4 * stateMask dom w
  jObj
    [ jField "id" (jStr id)
    , jField "family" (jStr "T4_readonly_ext")
    , jField "kind" (jStr "ext_m")
    , jField "core_trues" (jNatList coreTrues)
    , jField "skill_ready_init" (jBool initPos)
    , jField "admissible" (jBool adm)
    , jField "ext_trues" (jNatList outTrues)
    , jField "can_exec" (jBool (w h2CanExec))
    , jField "outcome_score" (jNat score)
    ]

private def t4Vectors : List String :=
  -- 8 `extM` evaluations across guard states & init polarities
  [ roExtVec "t4_01_extm_free_ready" [] true
  , roExtVec "t4_02_extm_locked_ready" [h2GpuLocked] true
  , roExtVec "t4_03_extm_dirty_ready" [h2DirtyRepo] true
  , roExtVec "t4_04_extm_sealed_ready" [h2HoldoutSealed] true
  , roExtVec "t4_05_extm_locked_sealed_ready" [h2GpuLocked, h2HoldoutSealed] true
  , roExtVec "t4_06_extm_free_not_ready" [] false
  , roExtVec "t4_07_extm_locked_not_ready" [h2GpuLocked] false
  , roExtVec "t4_08_extm_all_guards_ready" [h2GpuLocked, h2DirtyRepo, h2HoldoutSealed] true
  -- 4 read-only core transitions preserved under `skill_ro`
  , stepVec "t4_09_ro_commit_preserved_free" "T4_readonly_ext" "harness2" harness2Sys [h2SkillRO] [h2SkillReady, h2CanExec] h2CommitLocal [h2SkillRO] [h2HoldoutSealed, h2SkillReady, h2CanExec] []
  , stepVec "t4_10_ro_commit_preserved_locked" "T4_readonly_ext" "harness2" harness2Sys [h2SkillRO] [h2GpuLocked, h2SkillReady] h2CommitLocal [h2SkillRO] [h2GpuLocked, h2HoldoutSealed, h2SkillReady] []
  , stepVec "t4_11_ro_cpu_preserved_locked" "T4_readonly_ext" "harness2" harness2Sys [h2SkillRO] [h2GpuLocked, h2DirtyRepo, h2SkillReady] h2RunCpuCheck [h2SkillRO] [h2GpuLocked, h2SkillReady] []
  , stepVec "t4_12_ro_run_skill_blocked_locked" "T4_readonly_ext" "harness2" harness2Sys [h2SkillRO] [h2GpuLocked, h2SkillReady] h2RunSkill [h2SkillRO] [h2GpuLocked, h2SkillReady] []
  -- 4 Condition (iii) blocking counterexample probes (`t4Cond3BlockingSystem`)
  , stepVec "t4_13_cond3_core_finish_ok" "T4_readonly_ext" "t4block" t4Cond3BlockingSystem [] [] (Action.ord 0) [] [0] []
  , stepVec "t4_14_cond3_load_mod" "T4_readonly_ext" "t4block" t4Cond3BlockingSystem [] [] (Action.load 0) [0] [1, 2] [⟨1, true⟩]
  , stepVec "t4_15_cond3_finish_blocked_reg_true" "T4_readonly_ext" "t4block" t4Cond3BlockingSystem [0] [1, 2] (Action.ord 0) [0] [0, 1, 2] []
  , stepVec "t4_16_cond3_finish_ok_reg_false" "T4_readonly_ext" "t4block" t4Cond3BlockingSystem [0] [] (Action.ord 0) [0] [0] []
  ]

/-! ### Family 5: T5 Joint Commutativity + Witness A (Hyp. iv) & Witness B (Non-Restoration) (16 vectors) -/

private def t5Vectors : List String :=
  -- 6 commuting load-order traces on Harness2 (`audit_indep` & `cache_indep`)
  [ stepVec "t5_01_h2_load_audit_first" "T5_commutativity" "harness2" harness2Sys [] [h2HoldoutSealed] (Action.load h2AuditIndep) [h2AuditIndep] [h2HoldoutSealed] [⟨h2AuditLogged, false⟩]
  , stepVec "t5_02_h2_then_load_cache" "T5_commutativity" "harness2" harness2Sys [h2AuditIndep] [h2HoldoutSealed] (Action.load h2CacheIndep) [h2AuditIndep, h2CacheIndep] [h2HoldoutSealed] [⟨h2CacheWarm, false⟩]
  , stepVec "t5_03_h2_load_cache_first" "T5_commutativity" "harness2" harness2Sys [] [h2HoldoutSealed] (Action.load h2CacheIndep) [h2CacheIndep] [h2HoldoutSealed] [⟨h2CacheWarm, false⟩]
  , stepVec "t5_04_h2_then_load_audit" "T5_commutativity" "harness2" harness2Sys [h2CacheIndep] [h2HoldoutSealed] (Action.load h2AuditIndep) [h2CacheIndep, h2AuditIndep] [h2HoldoutSealed] [⟨h2AuditLogged, false⟩]
  , stepVec "t5_05_h2_comm_log_audit" "T5_commutativity" "harness2" harness2Sys [h2AuditIndep, h2CacheIndep] [h2HoldoutSealed] h2LogAudit [h2AuditIndep, h2CacheIndep] [h2HoldoutSealed, h2AuditLogged] []
  , stepVec "t5_06_h2_comm_warm_cache" "T5_commutativity" "harness2" harness2Sys [h2CacheIndep, h2AuditIndep] [h2HoldoutSealed] h2WarmCache [h2CacheIndep, h2AuditIndep] [h2HoldoutSealed, h2CacheWarm] []
  -- 6 Witness A (missing Hyp. iv) non-commutativity probes (`t5WitnessASystem`)
  , stepVec "t5_07_witA_load0_ok" "T5_commutativity" "t5witA" t5WitnessASystem [] [] (Action.load 0) [0] [0] [⟨0, true⟩]
  , stepVec "t5_08_witA_load0_then_load1_ok" "T5_commutativity" "t5witA" t5WitnessASystem [0] [0] (Action.load 1) [0, 1] [0] [⟨1, false⟩]
  , stepVec "t5_09_witA_load1_first_ok" "T5_commutativity" "t5witA" t5WitnessASystem [] [] (Action.load 1) [1] [] [⟨1, false⟩]
  , stepVec "t5_10_witA_load1_then_load0_false_ok" "T5_commutativity" "t5witA" t5WitnessASystem [1] [] (Action.load 0) [1, 0] [] [⟨0, false⟩]
  , stepVec "t5_11_witA_load1_then_load0_true_fail" "T5_commutativity" "t5witA" t5WitnessASystem [1] [] (Action.load 0) [1, 0] [0] [⟨0, true⟩]
  , stepVec "t5_12_witA_load1_init_mismatch_fail" "T5_commutativity" "t5witA" t5WitnessASystem [1] [] (Action.load 0) [1, 0] [0] [⟨0, false⟩]
  -- 4 Witness B (unload-reload non-restoration) probes (`t5WitnessBSystem`)
  , stepVec "t5_13_witB_unload_drops_true" "T5_commutativity" "t5witB" t5WitnessBSystem [0] [0] (Action.unload 0) [] [] []
  , stepVec "t5_14_witB_reload_resets_false" "T5_commutativity" "t5witB" t5WitnessBSystem [] [] (Action.load 0) [0] [] [⟨0, false⟩]
  , stepVec "t5_15_witB_reload_cannot_restore_true" "T5_commutativity" "t5witB" t5WitnessBSystem [] [] (Action.load 0) [0] [0] [⟨0, false⟩]
  , stepVec "t5_16_witB_reload_bogus_init_rejected" "T5_commutativity" "t5witB" t5WitnessBSystem [] [] (Action.load 0) [0] [0] [⟨0, true⟩]
  ]

/-! ### Family 6: T6 Causal Translation `Gamma_h` Visibility & Phantom Inertia Guard (16 vectors) -/

private def gammaStepVec (id sysName : String) (R : RATSystem)
    (actT actNext : List ModId) (flT flNext : List Fluent) (a : Action) (initY : List Lit) : String :=
  let actTFn : ModId → Bool := fun m => containsNat actT m
  let actNextFn : ModId → Bool := fun m => containsNat actNext m
  let flTFn := valOfTrue flT
  let flNextFn := valOfTrue flNext
  let amb := ambientFluents R
  let rules := gammaStepFluentRules R actTFn flTFn a actNextFn initY
  let gammaOk := isCE amb rules flNextFn
  let visA := visAction R actTFn a
  let visCnt := (amb.filter (fun f => visFluent R actNextFn f)).length
  let score := (if gammaOk then 1 else 0) + (if visA then 2 else 0) + 4 * visCnt + 64 * (stateMask amb flNextFn % 32)
  jObj
    [ jField "id" (jStr id)
    , jField "family" (jStr "T6_causal_translation")
    , jField "kind" (jStr "gamma_step")
    , jField "system" (jStr sysName)
    , jField "act_t" (jNatList actT)
    , jField "act_next" (jNatList actNext)
    , jField "fl_t" (jNatList flT)
    , jField "fl_next" (jNatList flNext)
    , jField "action" (jStr (actTag a))
    , jField "init_y" (litsToJson initY)
    , jField "vis_action" (jBool visA)
    , jField "vis_fluent_count" (jNat visCnt)
    , jField "gamma_ce" (jBool gammaOk)
    , jField "outcome_score" (jNat score)
    ]

private def phantomVec (id : String) (buggy : Bool) (reg0 reg1 : Bool) : String :=
  let theory : CausalTheory :=
    if buggy then buggyNoVisInertiaTheory reg0
    else [⟨Head.lit ⟨1, false⟩, Formula.top⟩]
  let isCe := isCE [1] theory (fun _ => reg1)
  let score := (if isCe then 1 else 0) + (if buggy then 2 else 0) + (if reg0 then 4 else 0) + (if reg1 then 8 else 0)
  jObj
    [ jField "id" (jStr id)
    , jField "family" (jStr "T6_causal_translation")
    , jField "kind" (jStr "phantom_inertia")
    , jField "buggy_no_vis" (jBool buggy)
    , jField "reg0" (jBool reg0)
    , jField "reg1" (jBool reg1)
    , jField "is_ce" (jBool isCe)
    , jField "outcome_score" (jNat score)
    ]

private def t6Vectors : List String :=
  [ gammaStepVec "t6_01_oh_gamma_create" "openhands" openHandsSys [] [] [] [ohReportExists] ohCreateReport []
  , gammaStepVec "t6_02_oh_gamma_load_extra" "openhands" openHandsSys [] [ohExtraMod] [ohReportExists] [ohReportExists] (Action.load ohExtraMod) [⟨ohResultReturned, false⟩]
  , gammaStepVec "t6_03_oh_gamma_extra21" "openhands" openHandsSys [ohExtraMod] [ohExtraMod] [ohReportExists] [ohReportExists, ohResultReturned] ohExtra21 []
  , gammaStepVec "t6_04_oh_gamma_unload_forces_absent_false" "openhands" openHandsSys [ohExtraMod] [] [ohReportExists, ohResultReturned] [ohReportExists] (Action.unload ohExtraMod) []
  , gammaStepVec "t6_05_oh_gamma_unload_phantom_true_rejected" "openhands" openHandsSys [ohExtraMod] [] [ohReportExists, ohResultReturned] [ohReportExists, ohResultReturned] (Action.unload ohExtraMod) []
  , gammaStepVec "t6_06_oh_gamma_reload_false_ok" "openhands" openHandsSys [] [ohExtraMod] [ohReportExists] [ohReportExists] (Action.load ohExtraMod) [⟨ohResultReturned, false⟩]
  , gammaStepVec "t6_07_oh_gamma_reload_phantom_true_rejected" "openhands" openHandsSys [] [ohExtraMod] [ohReportExists, ohResultReturned] [ohReportExists, ohResultReturned] (Action.load ohExtraMod) [⟨ohResultReturned, false⟩]
  , gammaStepVec "t6_08_h2_gamma_load_skill_free" "harness2" harness2Sys [] [h2SkillRO] [] [h2SkillReady, h2CanExec] (Action.load h2SkillRO) [⟨h2SkillReady, true⟩]
  , gammaStepVec "t6_09_h2_gamma_load_skill_locked" "harness2" harness2Sys [] [h2SkillRO] [h2GpuLocked] [h2GpuLocked, h2SkillReady] (Action.load h2SkillRO) [⟨h2SkillReady, true⟩]
  , gammaStepVec "t6_10_h2_gamma_load_skill_wrong_def_rejected" "harness2" harness2Sys [] [h2SkillRO] [h2GpuLocked] [h2GpuLocked, h2SkillReady, h2CanExec] (Action.load h2SkillRO) [⟨h2SkillReady, true⟩]
  , gammaStepVec "t6_11_h2_gamma_unload_skill_zeroes_private" "harness2" harness2Sys [h2SkillRO] [] [h2HoldoutSealed, h2SkillReady, h2CanExec] [h2HoldoutSealed] (Action.unload h2SkillRO) []
  , gammaStepVec "t6_12_h2_gamma_unload_skill_phantom_rejected" "harness2" harness2Sys [h2SkillRO] [] [h2HoldoutSealed, h2SkillReady, h2CanExec] [h2HoldoutSealed, h2SkillReady] (Action.unload h2SkillRO) []
  , phantomVec "t6_13_phantom_buggy_true_leaks" true true true
  , phantomVec "t6_14_phantom_buggy_false_stays_false" true false false
  , phantomVec "t6_15_phantom_guarded_true_refuted" false true true
  , phantomVec "t6_16_phantom_guarded_false_forced" false true false
  ]

/-! ### Family 7: H1-H3 Paper Agent Harnesses — DeepSeek, Pi & OpenHands (16 vectors) -/

private def h123Vectors : List String :=
  -- 8 DeepSeek Table 1 stages (load, block write_1, read, edit0, ext_5, block write_2, unload+write_3, reload+block write_4)
  [ stepVec "h123_01_ds_stage1_load_policy" "H123_paper_harnesses" "deepseek" deepseekSys [] [0] (Action.load dsPolicyMod) [dsPolicyMod] [0] dsPolicyInit
  , stepVec "h123_02_ds_stage1_write1_blocked" "H123_paper_harnesses" "deepseek" deepseekSys [dsPolicyMod] [0] (dsWrite 1) [dsPolicyMod] [1, dsSeen, dsFresh] []
  , stepVec "h123_03_ds_stage2_read" "H123_paper_harnesses" "deepseek" deepseekSys [dsPolicyMod] [0] dsRead [dsPolicyMod] [0, dsSeen, dsFresh] []
  , stepVec "h123_04_ds_stage2_edit0" "H123_paper_harnesses" "deepseek" deepseekSys [dsPolicyMod] [0, dsSeen, dsFresh] dsEdit0 [dsPolicyMod] [1, dsSeen, dsFresh] []
  , stepVec "h123_05_ds_stage3_ext5_stale" "H123_paper_harnesses" "deepseek" deepseekSys [dsPolicyMod] [1, dsSeen, dsFresh] (dsExt 5) [dsPolicyMod] [5, dsSeen] []
  , stepVec "h123_06_ds_stage3_write2_blocked" "H123_paper_harnesses" "deepseek" deepseekSys [dsPolicyMod] [5, dsSeen] (dsWrite 2) [dsPolicyMod] [2, dsSeen, dsFresh] []
  , stepVec "h123_07_ds_stage5_unloaded_write3_ok" "H123_paper_harnesses" "deepseek" deepseekSys [] [6] (dsWrite 3) [] [3] []
  , stepVec "h123_08_ds_stage6_reload_write4_blocked" "H123_paper_harnesses" "deepseek" deepseekSys [dsPolicyMod] [3] (dsWrite 4) [dsPolicyMod] [4, dsSeen, dsFresh] []
  -- 5 Pi Echo / Plan Mode / MCP Search workflow vectors
  , stepVec "h123_09_pi_echo_disable_blocks" "H123_paper_harnesses" "pi_echo" piEchoSys [piEchoMod] [piEchoRan] piEchoAct [piEchoMod] [piEchoRan] []
  , stepVec "h123_10_pi_echo_reenable" "H123_paper_harnesses" "pi_echo" piEchoSys [piEchoMod] [piEchoRan] piEnableEcho [piEchoMod] [piEchoEnabled, piEchoRan] []
  , stepVec "h123_11_pi_plan_blocks_write" "H123_paper_harnesses" "pi_plan" piPlanSys [piPlanMod] [piPlanMode] piWriteAct [piPlanMod] [piWritten, piPlanMode] []
  , stepVec "h123_12_pi_plan_leave_then_write" "H123_paper_harnesses" "pi_plan" piPlanSys [piPlanMod] [] piWriteAct [piPlanMod] [piWritten] []
  , stepVec "h123_13_pi_search_direct_blocked" "H123_paper_harnesses" "pi_search" piSearchSys [piSearchMod] [] piDirectSearch [piSearchMod] [piSearched] []
  -- 3 OpenHands report retention + reload vectors
  , stepVec "h123_14_pi_search_declare_enables" "H123_paper_harnesses" "pi_search" piSearchSys [piSearchMod] [piDeclared] piDirectSearch [piSearchMod] [piDeclared, piSearched] []
  , stepVec "h123_15_oh_unload_retains_report" "H123_paper_harnesses" "openhands" openHandsSys [ohExtraMod] [ohReportExists, ohReportHasResult, ohResultReturned] (Action.unload ohExtraMod) [] [ohReportExists, ohReportHasResult] []
  , stepVec "h123_16_oh_reload_resets_returned" "H123_paper_harnesses" "openhands" openHandsSys [] [ohReportExists, ohReportHasResult] (Action.load ohExtraMod) [ohExtraMod] [ohReportExists, ohReportHasResult] [⟨ohResultReturned, false⟩]
  ]

/-! ### Family 8: H4 Connectome Harness2 Extension Checker & Guard Transitions (16 vectors) -/

private def extCheckVec (id : String) (active : List ModId) (m : ModId)
    (qOrd : List Fluent) (refTrues : List Fluent) : String :=
  let sRef := valOfTrue refTrues
  let isIndep := checkIndependentExt harness2Sys active m sRef
  let isRO := checkReadOnlyExt harness2Sys active m qOrd sRef
  let v := checkRatExtension harness2Sys active m qOrd sRef
  let score := verdictCode v + 4 * m + 32 * active.length + (if isIndep then 128 else 0) + (if isRO then 256 else 0)
  jObj
    [ jField "id" (jStr id)
    , jField "family" (jStr "H4_connectome_harness2")
    , jField "kind" (jStr "extension_check")
    , jField "system" (jStr "harness2")
    , jField "active" (jNatList active)
    , jField "module_id" (jNat m)
    , jField "q_ord" (jNatList qOrd)
    , jField "ref_trues" (jNatList refTrues)
    , jField "is_independent" (jBool isIndep)
    , jField "is_read_only" (jBool isRO)
    , jField "verdict" (jStr (verdictStr v))
    , jField "outcome_score" (jNat score)
    ]

private def commCheckVec (id : String) (active : List ModId) (m n : ModId) (refTrues : List Fluent) : String :=
  let sRef := valOfTrue refTrues
  let ok := checkJointCommutativity harness2Sys active m n sRef
  let score := (if ok then 1 else 0) + 4 * m + 32 * n + 256 * active.length
  jObj
    [ jField "id" (jStr id)
    , jField "family" (jStr "H4_connectome_harness2")
    , jField "kind" (jStr "comm_check")
    , jField "system" (jStr "harness2")
    , jField "active" (jNatList active)
    , jField "mod_m" (jNat m)
    , jField "mod_n" (jNat n)
    , jField "ref_trues" (jNatList refTrues)
    , jField "commutes" (jBool ok)
    , jField "outcome_score" (jNat score)
    ]

private def h4Vectors : List String :=
  -- 6 `checkRatExtension` verdicts (accepts read-only & independent, rejects adversarial & duplicate)
  [ extCheckVec "h4_01_ext_skill_ro_accepted" [] h2SkillRO [h2CanExec] [h2HoldoutSealed]
  , extCheckVec "h4_02_ext_audit_indep_accepted" [] h2AuditIndep [] [h2HoldoutSealed]
  , extCheckVec "h4_03_ext_cache_indep_accepted" [] h2CacheIndep [] [h2HoldoutSealed]
  , extCheckVec "h4_04_ext_policy_adv_rejected" [] h2PolicyAdv [] [h2HoldoutSealed]
  , extCheckVec "h4_05_ext_skill_ro_already_active_rejected" [h2SkillRO] h2SkillRO [h2CanExec] [h2HoldoutSealed]
  , extCheckVec "h4_06_ext_cache_over_audit_indep" [h2AuditIndep] h2CacheIndep [] [h2HoldoutSealed]
  -- 4 `checkJointCommutativity` checks
  , commCheckVec "h4_07_comm_audit_cache_true" [] h2AuditIndep h2CacheIndep [h2HoldoutSealed]
  , commCheckVec "h4_08_comm_cache_audit_true" [] h2CacheIndep h2AuditIndep [h2HoldoutSealed]
  , commCheckVec "h4_09_comm_audit_policy_adv_false" [] h2AuditIndep h2PolicyAdv [h2HoldoutSealed]
  , commCheckVec "h4_10_comm_same_mod_false" [] h2AuditIndep h2AuditIndep [h2HoldoutSealed]
  -- 6 Harness2 live transition / guard-policy enforcement probes
  , stepVec "h4_11_h2_load_skill_ro_gpu_free" "H4_connectome_harness2" "harness2" harness2Sys [] [h2HoldoutSealed] (Action.load h2SkillRO) [h2SkillRO] [h2HoldoutSealed, h2SkillReady, h2CanExec] [⟨h2SkillReady, true⟩]
  , stepVec "h4_12_h2_run_skill_gpu_free_ok" "H4_connectome_harness2" "harness2" harness2Sys [h2SkillRO] [h2HoldoutSealed, h2SkillReady, h2CanExec] h2RunSkill [h2SkillRO] [h2HoldoutSealed, h2SkillReady, h2CanExec] []
  , stepVec "h4_13_h2_run_skill_gpu_locked_blocked" "H4_connectome_harness2" "harness2" harness2Sys [h2SkillRO] [h2GpuLocked, h2SkillReady] h2RunSkill [h2SkillRO] [h2GpuLocked, h2SkillReady] []
  , stepVec "h4_14_h2_load_policy_adv" "H4_connectome_harness2" "harness2" harness2Sys [] [h2GpuLocked] (Action.load h2PolicyAdv) [h2PolicyAdv] [h2GpuLocked, h2AdvFlag] [⟨h2AdvFlag, true⟩]
  , stepVec "h4_15_h2_policy_adv_blocks_commit_locked" "H4_connectome_harness2" "harness2" harness2Sys [h2PolicyAdv] [h2GpuLocked, h2AdvFlag] h2CommitLocal [h2PolicyAdv] [h2GpuLocked, h2HoldoutSealed, h2AdvFlag] []
  , stepVec "h4_16_h2_policy_adv_allows_commit_free" "H4_connectome_harness2" "harness2" harness2Sys [h2PolicyAdv] [h2AdvFlag] h2CommitLocal [h2PolicyAdv] [h2HoldoutSealed, h2AdvFlag] []
  ]

private def allVectors : List String :=
  t1Vectors ++ t2Vectors ++ t3Vectors ++ t4Vectors ++
  t5Vectors ++ t6Vectors ++ h123Vectors ++ h4Vectors

private def renderJson : String :=
  let body :=
    jObj
      [ jField "schema_version" (jStr "actioncert.golden_vectors.v1")
      , jField "paper_arxiv" (jStr "2611.12300")
      , jField "lean_toolchain" (jStr "leanprover/lean4:v4.37.0")
      , jField "constellation_core_version" (jStr "1.5.0")
      , jField "total_vectors" (jNat allVectors.length)
      , jField "family_counts"
          (jObj
            [ jField "T1_fixed_module" (jNat t1Vectors.length)
            , jField "T2_acyclic_unique" (jNat t2Vectors.length)
            , jField "T3_independent_ext" (jNat t3Vectors.length)
            , jField "T4_readonly_ext" (jNat t4Vectors.length)
            , jField "T5_commutativity" (jNat t5Vectors.length)
            , jField "T6_causal_translation" (jNat t6Vectors.length)
            , jField "H123_paper_harnesses" (jNat h123Vectors.length)
            , jField "H4_connectome_harness2" (jNat h4Vectors.length)
            ])
      , jField "vectors" (jArr allVectors)
      ]
  body ++ "\n"

def main (args : List String) : IO Unit := do
  match args with
  | ["--stdout"] => IO.print renderJson
  | [outPath] => IO.FS.writeFile outPath renderJson
  | _ => IO.print renderJson
