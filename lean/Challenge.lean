/-
  Challenge — Palomar Mirror of Headline T1–T6 Theorems, Sharpness Witnesses & 4 Agent Harnesses
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every headline theorem is pinned with `#guard_msgs (whitespace := lax) in #print axioms`
  confirming axiom usage strictly <= {propext}.
-/
import ActionCert

open ConstellationCore.Protocol
open ActionCert.Spec
open ActionCert.Syntax
open ActionCert.Semantics
open ActionCert.FixedAndUnique
open ActionCert.Preservation
open ActionCert.Commutativity
open ActionCert.CausalTranslation
open ActionCert.HarnessModels

/-! ### T1: Fixed-Module Equivalence (Prop. 1 & Cor. 1) & Reconfiguration Sharpness -/

example (R : RATSystem) (K K' : List ModId)
    (hWF : WellFormedDesc (activeDesc R K)) (s s' : Valuation) (aid : ActionId) :
    ratStep R ⟨K, s⟩ (Action.ord aid) ⟨K', s'⟩ ↔
      K' = K ∧ ordTransition (activeDesc R K) s (Action.ord aid) s' :=
  prop1_fixed_module_equiv R K K' hWF s s' aid

example (R : RATSystem) (K : List ModId)
    (hWF : WellFormedDesc (activeDesc R K))
    (α : List Action) (hNoReconf : ∀ a, a ∈ α → a.isReconf = false)
    (s s' : Valuation) (K' : List ModId) :
    ratExec R ⟨K, s⟩ α ⟨K', s'⟩ ↔ K' = K ∧ ordExec (activeDesc R K) s α s' :=
  cor1_fixed_module_trace_equiv R K hWF α hNoReconf s s' K'

example : nextModules [] (Action.load 0) ≠ [] :=
  t1_reconf_breaks_fixed_K_witness

/-! ### T2: Acyclic Static Uniqueness & Constructive Evaluator (Props. 2–3) & Cyclic Sharpness -/

example (D : ActionDesc) (ord : List Fluent)
    (hAcy : IsAcyclicStaticOrder D ord) (X : Valuation) :
    UniqueClosureSpec D.sig.allFluents (inClosureDesc D X) :=
  prop2_acyclic_closure_unique D ord hAcy X

example (R : RATSystem) (K : List ModId) (s : Valuation) (a : Action)
    (Y : List Lit) (ord : List Fluent)
    (hInit : combinedInit R K (nextModules K a) s = [Y])
    (hOrd : IsAcyclicStepOrder (staticRules (activeDesc R (nextModules K a)) ++
              dynamicRulesRAT (activeDesc R K) (activeDesc R (nextModules K a)) s a)
              (activeDesc R (nextModules K a)).sig.allFluents ord) :
    UniqueSuccessorSpec (activeDesc R (nextModules K a)).sig.allFluents
      (fun s' => ratStep R ⟨K, s⟩ a ⟨nextModules K a, s'⟩) :=
  prop3_acyclic_unique_successor R K s a Y ord hInit hOrd

example :
    inClosureDesc cyclicStaticDesc (fun _ => false) (fun _ => false) ∧
    inClosureDesc cyclicStaticDesc (fun _ => false) (fun _ => true) ∧
    ¬ AgreeOn cyclicStaticDesc.sig.allFluents (fun _ => false) (fun _ => true) :=
  t2_cyclic_static_two_closures_witness

/-! ### T3: Independent Extension Projection Preservation (Def. 5, Lem. 1, Thm. 1) & Sec. 5.3 Blocker -/

example (R : RATSystem) (K : List ModId) (m : ModId)
    (hIndep : IsIndependentExt R K m) (X : Valuation) (s : Valuation) :
    inClosureDesc (activeDesc R (K ++ [m])) X s ↔
      inClosureDesc (activeDesc R K) X s ∧ inClosureDesc (R.modOf m).desc X s :=
  lem1_independent_closure_product R K m hIndep X s

example (R : RATSystem) (K : List ModId) (m : ModId)
    (hIndep : IsIndependentExt R K m) (s : Valuation)
    (hAdmS : isAdmissibleDesc (activeDesc R K) s)
    (hEna : isEnabledRAT R K (Action.load m) s = true) :
    ProjectionPreservedSpec (activeDesc R K).sig.allFluents
      (fun w => ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], w⟩)
      (fun v => InSucc0 R K s v) :=
  thm1_part1_independent_load_projection R K m hIndep s hAdmS hEna

example (R : RATSystem) (K : List ModId) (m : ModId)
    (hIndep : IsIndependentExt R K m) (s u : Valuation)
    (hAdmS : isAdmissibleDesc (activeDesc R K) s)
    (hAdmU : isAdmissibleDesc (activeDesc R (K ++ [m])) u)
    (hAgUS : AgreeOn (activeDesc R K).sig.allFluents u s)
    (aid : ActionId) (hActK : Action.ord aid ∈ (activeDesc R K).sig.actions) :
    ProjectionPreservedSpec (activeDesc R K).sig.allFluents
      (fun w => ratStep R ⟨K ++ [m], u⟩ (Action.ord aid) ⟨K ++ [m], w⟩)
      (fun v => ratStep R ⟨K, s⟩ (Action.ord aid) ⟨K, v⟩) :=
  thm1_part2_independent_action_projection R K m hIndep s u hAdmS hAdmU hAgUS aid hActK

example :
    isEnabledRAT sec53PolicySystem [] (Action.load 0) (fun _ => true) = true ∧
    InSucc0 sec53PolicySystem [] (fun _ => true) (fun _ => true) ∧
    ∀ w : Valuation, ¬ ratStep sec53PolicySystem ⟨[], fun _ => true⟩ (Action.load 0) ⟨[0], w⟩ :=
  t3_sec53_shared_policy_counterexample

/-! ### T4: Read-Only Extension Preservation (Thm. 2) & Condition (iii) Violation -/

example (R : RATSystem) (K : List ModId) (m : ModId) (qOrd : List Fluent)
    (hRO : IsReadOnlyExt R K m qOrd) (s : Valuation)
    (hAdmS : isAdmissibleDesc (activeDesc R K) s) (Y : List Lit)
    (hY : CompleteLitList (roPrivateBasic (activeDesc R K) (R.modOf m).desc) Y)
    (aid : ActionId) (hActK : Action.ord aid ∈ (activeDesc R K).sig.actions) :
    ProjectionPreservedSpec (activeDesc R K).sig.allFluents
      (fun w => ratStep R ⟨K ++ [m], extM (R.modOf m).desc qOrd s Y⟩ (Action.ord aid) ⟨K ++ [m], w⟩)
      (fun v => ratStep R ⟨K, s⟩ (Action.ord aid) ⟨K, v⟩) :=
  thm2_part1_readonly_action_projection R K m qOrd hRO s hAdmS Y hY aid hActK

example (R : RATSystem) (K : List ModId) (m : ModId) (qOrd : List Fluent)
    (hRO : IsReadOnlyExt R K m qOrd) (s : Valuation)
    (hAdmS : isAdmissibleDesc (activeDesc R K) s)
    (hEna : isEnabledRAT R K (Action.load m) s = true)
    (hNoDynLoad : ∀ r, r ∈ (activeDesc R K).dynamicLaws → r.act ≠ Action.load m) :
    (∀ v Y, InSucc0 R K s v → Y ∈ (R.modOf m).initFn s →
      ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], extM (R.modOf m).desc qOrd v Y⟩) ∧
    (∃ w, ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], w⟩) :=
  thm2_part2_readonly_load_nonempty_image R K m qOrd hRO s hAdmS hEna hNoDynLoad

example :
    ratStep t4Cond3BlockingSystem ⟨[], fun _ => false⟩ (Action.ord 0) ⟨[], fun _ => true⟩ ∧
    ∀ w : Valuation, ¬ ratStep t4Cond3BlockingSystem
      ⟨[0], fun f => decide (f = 1) || decide (f = 2)⟩ (Action.ord 0) ⟨[0], w⟩ :=
  t4_cond3_blocking_violation_counterexample

/-! ### T5: Jointly Independent Load-Order Commutativity (Thm. 3) & Sec. 5.5 Witnesses A & B -/

example (R : RATSystem) (K : List ModId) (m n : ModId) (s : Valuation)
    (hAdmS : isAdmissibleDesc (activeDesc R K) s)
    (hJI : JointlyIndependent R K m n)
    (hUniqK : UniqueClosureSpec (activeDesc R K).sig.allFluents (inClosureDesc (activeDesc R K) s))
    (hEnaM : isEnabledRAT R K (Action.load m) s = true)
    (hEnaN : isEnabledRAT R K (Action.load n) s = true)
    (hInitUnch : InitUnchanged R K m n s)
    (hNoBasK : NoBasicStaticHeads (activeDesc R K))
    (hNoBasM : NoBasicStaticHeads (R.modOf m).desc)
    (hNoBasN : NoBasicStaticHeads (R.modOf n).desc) :
    (∀ w : Valuation,
      (∃ s1, ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], s1⟩ ∧
             ratStep R ⟨K ++ [m], s1⟩ (Action.load n) ⟨(K ++ [m]) ++ [n], w⟩) ↔
      (∃ s2, ratStep R ⟨K, s⟩ (Action.load n) ⟨K ++ [n], s2⟩ ∧
             ratStep R ⟨K ++ [n], s2⟩ (Action.load m) ⟨(K ++ [n]) ++ [m], w⟩)) ∧
    (∃ w : Valuation,
      ∃ s1, ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], s1⟩ ∧
            ratStep R ⟨K ++ [m], s1⟩ (Action.load n) ⟨(K ++ [m]) ++ [n], w⟩) :=
  thm3_load_order_commutativity R K m n s hAdmS hJI hUniqK hEnaM hEnaN hInitUnch hNoBasK hNoBasM hNoBasN

example (R : RATSystem) (K : List ModId) (m n : ModId) (s : Valuation)
    (hAdmS : isAdmissibleDesc (activeDesc R K) s)
    (hJI : JointlyIndependent R K m n)
    (hUniqK : UniqueClosureSpec (activeDesc R K).sig.allFluents (inClosureDesc (activeDesc R K) s))
    (hEnaM : isEnabledRAT R K (Action.load m) s = true)
    (hEnaN : isEnabledRAT R K (Action.load n) s = true)
    (hInitUnch : InitUnchanged R K m n s)
    (hNoBasK : NoBasicStaticHeads (activeDesc R K))
    (hNoBasM : NoBasicStaticHeads (R.modOf m).desc)
    (hNoBasN : NoBasicStaticHeads (R.modOf n).desc) :
    LoadOrderCommutesSpec (activeDesc R ((K ++ [m]) ++ [n])).sig.allFluents
      (fun w => ∃ s1, ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], s1⟩ ∧
                      ratStep R ⟨K ++ [m], s1⟩ (Action.load n) ⟨(K ++ [m]) ++ [n], w⟩)
      (fun w => ∃ s2, ratStep R ⟨K, s⟩ (Action.load n) ⟨K ++ [n], s2⟩ ∧
                      ratStep R ⟨K ++ [n], s2⟩ (Action.load m) ⟨(K ++ [n]) ++ [m], w⟩) :=
  thm3_satisfies_spec R K m n s hAdmS hJI hUniqK hEnaM hEnaN hInitUnch hNoBasK hNoBasM hNoBasN

example :
    (∃ s1, ratStep t5WitnessASystem ⟨[], fun _ => false⟩ (Action.load 0) ⟨[0], s1⟩ ∧
           ratStep t5WitnessASystem ⟨[0], s1⟩ (Action.load 1) ⟨[0, 1], fun f => decide (f = 0)⟩) ∧
    (∀ s2, ¬ (ratStep t5WitnessASystem ⟨[], fun _ => false⟩ (Action.load 1) ⟨[1], s2⟩ ∧
              ratStep t5WitnessASystem ⟨[1], s2⟩ (Action.load 0) ⟨[1, 0], fun f => decide (f = 0)⟩)) :=
  t5_witnessA_missing_hyp4_noncommutativity

example :
    ratStep t5WitnessBSystem ⟨[0], fun _ => true⟩ (Action.unload 0) ⟨[], fun _ => false⟩ ∧
    ratStep t5WitnessBSystem ⟨[], fun _ => false⟩ (Action.load 0) ⟨[0], fun _ => false⟩ ∧
    ∀ s1 s2,
      ratStep t5WitnessBSystem ⟨[0], fun _ => true⟩ (Action.unload 0) ⟨[], s1⟩ →
      ratStep t5WitnessBSystem ⟨[], s1⟩ (Action.load 0) ⟨[0], s2⟩ →
      s2 0 = false ∧ s2 0 ≠ (fun _ => true) 0 :=
  t5_witnessB_unload_reload_non_restoration

/-! ### T6: Exact Causal-Theory Translation `Gamma_h` (Def. 6, Thm. 5, Cors. 2–3) & Phantom Inertia -/

example (R : RATSystem) (hValid : ValidRATSystem R) (c0 : RATConfig) (α : List Action) :
    (∀ J, GammaIsCE R c0 α J →
      ratAdmissible R (decodeConfig R J 0) ∧
      ∀ (t : Nat) (ht : t < α.length),
        ratStep R (decodeConfig R J t) α[t] ⟨nextModules (decodeK R (J.actAt t)) α[t], J.flAt (t + 1)⟩) ∧
    (∀ (cs : Nat → RATConfig) (sel : Nat → List Lit),
      (∀ m, m ∈ c0.active → m ∈ R.modules) →
      cs 0 = c0 →
      ratAdmissible R c0 →
      (∀ (t : Nat) (ht : t < α.length),
        (match α[t] with | Action.ord _ => True | Action.load m => m ∈ R.modules | Action.unload m => m ∈ R.modules) ∧
        ratAdmissible R (cs t) ∧
        ratAdmissible R (cs (t + 1)) ∧
        isEnabledRAT R (cs t).active α[t] (cs t).state = true ∧
        (cs (t + 1)).active = nextModules (cs t).active α[t] ∧
        sel t ∈ combinedInit R (cs t).active (cs (t + 1)).active (cs t).state ∧
        IsCE (activeDesc R (cs (t + 1)).active).sig.allFluents
          (singleStepTheory R (cs t).active (cs t).state α[t] (cs (t + 1)).active (sel t))
          (cs (t + 1)).state) →
      GammaIsCE R c0 α (encodeTraceToGamma R α cs sel) ∧
      DecodesTrace R α.length (encodeTraceToGamma R α cs sel) cs) :=
  thm5_rat_causal_translation_bijection R hValid c0 α

example (R : RATSystem) (hValid : ValidRATSystem R)
    (c0 : RATConfig) (hSub0 : ∀ m, m ∈ c0.active → m ∈ R.modules) (α : List Action) :
    CausalTranslationBijectionSpec
      (IsRATExecutionTrace R c0 α)
      (GammaIsCE R c0 α)
      (DecodesTrace R α.length) :=
  thm5_satisfies_spec R hValid c0 hSub0 α

example (R : RATSystem) (hValid : ValidRATSystem R) (K : List ModId) (s0 : Valuation)
    (α : List Action) (hNoReconf : ∀ a, a ∈ α → a.isReconf = false)
    (J : GammaInterp) (hGamma : GammaIsCE R ⟨K, s0⟩ α J) :
    (∀ t, t ≤ α.length → decodeK R (J.actAt t) = decodeK R (J.actAt 0)) ∧
    (∀ (t : Nat) (ht : t < α.length),
      ordTransition (activeDesc R (decodeK R (J.actAt 0))) (J.flAt t) α[t] (J.flAt (t + 1))) :=
  cor2_fixed_module_translation R hValid K s0 α hNoReconf J hGamma

example (R : RATSystem) (hValid : ValidRATSystem R) (c0 : RATConfig) (h : Nat)
    (J : GammaInterp) (hPlan : GammaPlanIsCE R c0 h J) :
    ∃ (α : List Action), ∃ (hlen : α.length = h),
      ratAdmissible R (decodeConfig R J 0) ∧
      (∀ (t : Nat) (ht : t < h),
        let a := α[t]'(hlen.symm ▸ ht)
        J.occAt t a = true ∧
        (∀ b, b ≠ a → J.occAt t b = false) ∧
        ratStep R (decodeConfig R J t) a
          ⟨nextModules (decodeK R (J.actAt t)) a, J.flAt (t + 1)⟩) :=
  cor3_bounded_planning_encoding R hValid c0 h J hPlan

example :
    IsCE [1] (buggyNoVisInertiaTheory true) (fun _ => true) ∧
    (¬ IsCE [1] [⟨Head.lit ⟨1, false⟩, Formula.top⟩] (fun _ => true)) ∧
    IsCE [1] [⟨Head.lit ⟨1, false⟩, Formula.top⟩] (fun _ => false) :=
  t6_dropped_vis_phantom_inertia_counterexample

/-! ### Four Executable Harness Models, Protocol Invariance & WireJson Hygiene -/

example (R : RATSystem) (initP : RATConfig → Prop) (hInit : ∀ c, initP c → ratAdmissible R c) :
    ReachableInvariantSpec (ratTransSys R initP) (ratAdmissible R) :=
  rat_admissible_all_reachable R initP hInit

example (R : RATSystem) (initP : RATConfig → Prop) {c0 c : RATConfig}
    (hr : ReachableFrom (ratNoUnloadTransSys R initP) c0 c) :
    c0.active.length ≤ c.active.length :=
  rat_no_unload_no_module_count_rollback R initP hr

example : IsIndependentExt openHandsSys [] ohExtraMod :=
  openhands_extra_is_independent_ext

example : IsReadOnlyExt harness2Sys [] h2SkillRO [h2CanExec] :=
  harness2_skill_ro_is_readonly_ext

example : JointlyIndependent harness2Sys [] h2AuditIndep h2CacheIndep :=
  harness2_audit_cache_jointly_independent

example : WireJsonLfSafeSpec :=
  actioncert_wire_json_lf_hygiene

/-! ### Exhaustive Headline Axiom-Ceiling Pins (`<= {propext}`) -/

/-- info: 'ActionCert.FixedAndUnique.prop1_fixed_module_equiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.FixedAndUnique.prop1_fixed_module_equiv

/-- info: 'ActionCert.FixedAndUnique.cor1_fixed_module_trace_equiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.FixedAndUnique.cor1_fixed_module_trace_equiv

/-- info: 'ActionCert.FixedAndUnique.t1_reconf_breaks_fixed_K_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.FixedAndUnique.t1_reconf_breaks_fixed_K_witness

/-- info: 'ActionCert.FixedAndUnique.prop2_acyclic_closure_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.FixedAndUnique.prop2_acyclic_closure_unique

/-- info: 'ActionCert.FixedAndUnique.prop3_evalAcyclicStep_complete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.FixedAndUnique.prop3_evalAcyclicStep_complete

/-- info: 'ActionCert.FixedAndUnique.prop3_acyclic_unique_successor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.FixedAndUnique.prop3_acyclic_unique_successor

/-- info: 'ActionCert.FixedAndUnique.t2_cyclic_static_two_closures_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.FixedAndUnique.t2_cyclic_static_two_closures_witness

/-- info: 'ActionCert.Preservation.lem1_independent_closure_product' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Preservation.lem1_independent_closure_product

/-- info: 'ActionCert.Preservation.thm1_part1_independent_load_projection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Preservation.thm1_part1_independent_load_projection

/-- info: 'ActionCert.Preservation.thm1_part2_independent_action_projection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Preservation.thm1_part2_independent_action_projection

/-- info: 'ActionCert.Preservation.t3_sec53_shared_policy_counterexample' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Preservation.t3_sec53_shared_policy_counterexample

/-- info: 'ActionCert.Preservation.thm2_part1_extM_admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Preservation.thm2_part1_extM_admissible

/-- info: 'ActionCert.Preservation.thm2_part1_readonly_action_projection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Preservation.thm2_part1_readonly_action_projection

/-- info: 'ActionCert.Preservation.thm2_part2_readonly_load_nonempty_image' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Preservation.thm2_part2_readonly_load_nonempty_image

/-- info: 'ActionCert.Preservation.t4_cond3_blocking_violation_counterexample' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Preservation.t4_cond3_blocking_violation_counterexample

/-- info: 'ActionCert.Commutativity.thm3_load_order_commutativity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Commutativity.thm3_load_order_commutativity

/-- info: 'ActionCert.Commutativity.thm3_satisfies_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Commutativity.thm3_satisfies_spec

/-- info: 'ActionCert.Commutativity.t5_witnessA_missing_hyp4_noncommutativity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Commutativity.t5_witnessA_missing_hyp4_noncommutativity

/-- info: 'ActionCert.Commutativity.t5_witnessB_unload_reload_non_restoration' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Commutativity.t5_witnessB_unload_reload_non_restoration

/-- info: 'ActionCert.CausalTranslation.thm5_gamma_ce_implies_rat_execution' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.CausalTranslation.thm5_gamma_ce_implies_rat_execution

/-- info: 'ActionCert.CausalTranslation.thm5_rat_execution_implies_gamma_ce' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.CausalTranslation.thm5_rat_execution_implies_gamma_ce

/-- info: 'ActionCert.CausalTranslation.thm5_rat_causal_translation_bijection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.CausalTranslation.thm5_rat_causal_translation_bijection

/-- info: 'ActionCert.CausalTranslation.thm5_satisfies_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.CausalTranslation.thm5_satisfies_spec

/-- info: 'ActionCert.CausalTranslation.cor2_fixed_module_translation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.CausalTranslation.cor2_fixed_module_translation

/-- info: 'ActionCert.CausalTranslation.cor3_bounded_planning_encoding' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.CausalTranslation.cor3_bounded_planning_encoding

/-- info: 'ActionCert.CausalTranslation.t6_dropped_vis_phantom_inertia_counterexample' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.CausalTranslation.t6_dropped_vis_phantom_inertia_counterexample

/-- info: 'ActionCert.Semantics.rat_admissible_all_reachable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Semantics.rat_admissible_all_reachable

/-- info: 'ActionCert.Semantics.rat_no_unload_no_module_count_rollback' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.Semantics.rat_no_unload_no_module_count_rollback

/-- info: 'ActionCert.HarnessModels.deepseek_table1_full_7stage_certified' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.deepseek_table1_full_7stage_certified

/-- info: 'ActionCert.HarnessModels.pi_echo_disable_enable_certified' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.pi_echo_disable_enable_certified

/-- info: 'ActionCert.HarnessModels.pi_plan_mode_blocks_until_exit_certified' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.pi_plan_mode_blocks_until_exit_certified

/-- info: 'ActionCert.HarnessModels.pi_mcp_search_lifecycle_certified' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.pi_mcp_search_lifecycle_certified

/-- info: 'ActionCert.HarnessModels.openhands_extra_is_independent_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.openhands_extra_is_independent_ext

/-- info: 'ActionCert.HarnessModels.openhands_unload_retains_report_and_reload_resets_certified' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.openhands_unload_retains_report_and_reload_resets_certified

/-- info: 'ActionCert.HarnessModels.harness2_skill_ro_is_readonly_ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.harness2_skill_ro_is_readonly_ext

/-- info: 'ActionCert.HarnessModels.harness2_audit_cache_jointly_independent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.harness2_audit_cache_jointly_independent

/-- info: 'ActionCert.HarnessModels.harness2_extension_checker_certified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.harness2_extension_checker_certified

/-- info: 'ActionCert.HarnessModels.actioncert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.actioncert_wire_json_lf_hygiene

/-- info: 'ActionCert.HarnessModels.actioncert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ActionCert.HarnessModels.actioncert_frontier_complete_pack
