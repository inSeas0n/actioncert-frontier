/-
  ActionCert.Preservation — T3 (Def. 5, Lem. 1, Thm. 1) & T4 (Thm. 2 Read-Only Extension)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Formalizes Sections 5.3 and 5.4 of Jianmin Ji (arXiv:2611.12300):
  - T3 (Def. 5, Lem. 1, Thm. 1): Independent module extension closure product (Eq. 9),
    loading projection onto `Succ^0_K(s)`, and non-reconfiguring action projection preservation.
  - T3 Sharpness (Sec. 5.3): Shared-interface policy module `caused ⊥ if taskDone` kills all
    successors from `{taskDone}`.
  - T4 (Thm. 2): Read-only shared-interface extension `ext_M(s, Y)` admissibility, exact core
    action projection preservation on `F0` (`thm2_part1_readonly_action_projection`), and
    `load(M)` `ext_M(v, Y)` image inclusion + nonemptiness (`thm2_part2_readonly_load_nonempty_image`).
  - T4 Sharpness: Violating Condition (iii) (`nonexecutable finishTask if reg`) destroys core
    transition preservation.
-/
import ActionCert.FixedAndUnique

namespace ActionCert.Preservation

open ConstellationCore
open ConstellationCore.CertComb
open ActionCert.Spec
open ActionCert.Syntax
open ActionCert.Semantics
open ActionCert.FixedAndUnique

/-! ### Complete Literal Assignments & Single-Module Load Helpers -/

/-- A literal list `Y` is a complete consistent assignment to `dom`. -/
def CompleteLitList (dom : List Fluent) (Y : List Lit) : Prop :=
  (∀ l, l ∈ Y → l.fluent ∈ dom) ∧
  (∀ f, f ∈ dom →
    (⟨f, true⟩ ∈ Y ∧ ⟨f, false⟩ ∉ Y) ∨ (⟨f, false⟩ ∈ Y ∧ ⟨f, true⟩ ∉ Y))

/-- Valuation induced by a literal list `Y` (true iff `⟨f, true⟩ ∈ Y`). -/
def valOfLits (Y : List Lit) (f : Fluent) : Bool :=
  Y.any (fun l => decide (l = ⟨f, true⟩))

theorem valOfLits_mem_iff {dom : List Fluent} {Y : List Lit}
    (hY : CompleteLitList dom Y) {f : Fluent} (hf : f ∈ dom) (b : Bool) :
    ⟨f, b⟩ ∈ Y ↔ valOfLits Y f = b := by
  unfold valOfLits
  cases hY.2 f hf with
  | inl ht =>
    have htrue : Y.any (fun l => decide (l = ⟨f, true⟩)) = true :=
      (any_eq_true_iff _ Y).mpr ⟨⟨f, true⟩, ht.1, decide_eq_true rfl⟩
    rw [htrue]
    cases b with
    | true => exact ⟨fun _ => rfl, fun _ => ht.1⟩
    | false => exact ⟨fun h => False.elim (ht.2 h), fun h => Bool.noConfusion h⟩
  | inr hf' =>
    have hfalse : Y.any (fun l => decide (l = ⟨f, true⟩)) = false := by
      apply (any_eq_false_iff _ Y).mpr
      intro l hl
      exact bool_eq_false_of_not_true (fun hd => hf'.2 ((of_decide_eq_true hd) ▸ hl))
    rw [hfalse]
    cases b with
    | false => exact ⟨fun _ => rfl, fun _ => hf'.1⟩
    | true => exact ⟨fun h => False.elim (hf'.2 h), fun h => Bool.noConfusion h⟩

theorem initRules_sameElems_basicFactRules {dom : List Fluent} {Y : List Lit}
    (hY : CompleteLitList dom Y) :
    SameElems (initRules Y) (basicFactRules dom (valOfLits Y)) := by
  intro r
  unfold initRules basicFactRules
  rw [mem_map_iff, mem_map_iff]
  constructor
  · intro ⟨l, hlY, hreq⟩
    have hf : l.fluent ∈ dom := hY.1 l hlY
    have hval : valOfLits Y l.fluent = l.pos := (valOfLits_mem_iff hY hf l.pos).mp hlY
    refine ⟨l.fluent, hf, ?_⟩
    rw [hval]
    exact hreq
  · intro ⟨f, hf, hreq⟩
    have hmem : ⟨f, valOfLits Y f⟩ ∈ Y := (valOfLits_mem_iff hY hf (valOfLits Y f)).mpr rfl
    exact ⟨⟨f, valOfLits Y f⟩, hmem, hreq⟩

theorem filter_append {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).filter p = xs.filter p ++ ys.filter p :=
  List.filter_append xs ys

theorem newModules_append_singleton (K : List ModId) (m : ModId) (hm : m ∉ K) :
    newModules K (K ++ [m]) = [m] := by
  unfold newModules
  rw [filter_append]
  have h1 : K.filter (fun x => !(containsNat K x)) = [] := newModules_self_nil K
  rw [h1]
  have hmf : containsNat K m = false := (containsNat_false_iff K m).mpr hm
  show ([] ++ List.filter (fun x => !(containsNat K x)) [m]) = [m]
  unfold List.filter
  rw [hmf]
  rfl

private theorem map_nil_append {α : Type} : ∀ (xs : List (List α)), xs.map (fun y => [] ++ y) = xs
  | [] => rfl
  | hd :: tl => congrArg (List.cons hd) (map_nil_append tl)

theorem combinedInit_load (R : RATSystem) (K : List ModId) (m : ModId) (hm : m ∉ K) (s : Valuation) :
    combinedInit R K (K ++ [m]) s = (R.modOf m).initFn s := by
  unfold combinedInit
  rw [newModules_append_singleton K m hm]
  show cartAppend [[]] ((R.modOf m).initFn s) = (R.modOf m).initFn s
  unfold cartAppend
  dsimp only [cartAppend]
  rw [map_nil_append, List.append_nil]

/-! ### `Succ^0_K(s)` (Static Laws + Inertia Without Dynamic Rules, Section 5.3) -/

/-- Causal theory `Static(K) ∪ {ℓ ⇐ ℓ | ℓ ∈ Base_K(s)}`. -/
def succ0Theory (D : ActionDesc) (s : Valuation) : CausalTheory :=
  staticRules D ++ ordInertiaRules D s

/-- `v ∈ Succ^0_K(s)` (Section 5.3). -/
def InSucc0 (R : RATSystem) (K : List ModId) (s v : Valuation) : Prop :=
  IsCE (activeDesc R K).sig.allFluents (succ0Theory (activeDesc R K) s) v

/-- Every causally admissible state `s` belongs to its own `Succ^0_K(s)` (Sec. 5.3). -/
theorem self_in_Succ0 (D : ActionDesc) (s : Valuation) (hadm : isAdmissibleDesc D s) :
    IsCE D.sig.allFluents (succ0Theory D s) s := by
  have ⟨hbot, hat⟩ := hadm.2
  constructor
  · intro r hr hh
    cases (mem_append_iff (staticRules D) (ordInertiaRules D s) r).mp hr with
    | inl hst => exact hbot r ((mem_append_iff _ _ r).mpr (Or.inr hst)) hh
    | inr hin =>
      match (mem_map_iff _ _ r).mp hin with
      | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
  · intro f hf
    have ⟨⟨r, hr, hh, hb⟩, hno⟩ := hat f hf
    constructor
    · cases (mem_append_iff (basicFactRules D.sig.basicFluents s) (staticRules D) r).mp hr with
      | inr hst => exact ⟨r, (mem_append_iff _ _ r).mpr (Or.inl hst), hh, hb⟩
      | inl hbf =>
        match (mem_map_iff _ _ r).mp hbf with
        | ⟨g, hgb, hreq⟩ =>
          rw [← hreq] at hh
          have hgf : g = f := congrArg Lit.fluent (Head.lit.inj hh)
          subst g
          refine ⟨⟨Head.lit ⟨f, s f⟩, Formula.ofLit ⟨f, s f⟩⟩,
            (mem_append_iff _ _ _).mpr (Or.inr ((mem_map_iff _ _ _).mpr ⟨f, hgb, rfl⟩)), rfl, ?_⟩
          rw [Formula.eval_ofLit]
          cases s f <;> rfl
    · intro r' hr' hh'
      cases (mem_append_iff (staticRules D) (ordInertiaRules D s) r').mp hr' with
      | inl hst => exact hno r' ((mem_append_iff _ _ r').mpr (Or.inr hst)) hh'
      | inr hin =>
        match (mem_map_iff _ _ r').mp hin with
        | ⟨g, _, hreq⟩ =>
          rw [← hreq] at hh'
          have hl := Head.lit.inj hh'
          have hgf : g = f := congrArg Lit.fluent hl
          have hpos : s g = !(s f) := congrArg Lit.pos hl
          rw [hgf] at hpos
          cases hsf : s f with
          | true => rw [hsf] at hpos; exact Bool.noConfusion hpos
          | false => rw [hsf] at hpos; exact Bool.noConfusion hpos

/-! ### T3: Definition 5, Lemma 1 & Theorem 1 (Independent Module Extension, Section 5.3) -/

/-- **Definition 5:** Module `m ∉ K` is an independent extension of `K`. -/
def IsIndependentExt (R : RATSystem) (K : List ModId) (m : ModId) : Prop :=
  let DK := activeDesc R K
  let M := R.modOf m
  m ∉ K ∧
  WellFormedDesc DK ∧
  WellFormedDesc M.desc ∧
  (∀ f, f ∈ M.desc.sig.allFluents → f ∉ DK.sig.allFluents) ∧
  (∀ a, a ∈ M.desc.sig.actions → a ∉ DK.sig.actions) ∧
  (∀ r, r ∈ DK.dynamicLaws → r.act ≠ Action.load m) ∧
  (∀ s, isAdmissibleDesc DK s →
    (∃ Y, Y ∈ M.initFn s) ∧
    (∀ Y, Y ∈ M.initFn s →
      CompleteLitList M.desc.sig.basicFluents Y ∧
      ∃ sM, inClosureDesc M.desc (valOfLits Y) sM))

theorem wf_heads_in_all (D : ActionDesc) (hWF : WellFormedDesc D) :
    TheoryHeadsIn D.sig.allFluents (staticRules D) ∧
    TheoryBodiesIn D.sig.allFluents (staticRules D) := by
  refine ⟨?_, ?_⟩
  · intro r hr l hh
    match (mem_map_iff _ D.staticLaws r).mp hr with
    | ⟨law, hlaw, hreq⟩ =>
      rw [← hreq] at hh
      exact (hWF.2.1 law hlaw).1 l hh
  · intro r hr f hf
    match (mem_map_iff _ D.staticLaws r).mp hr with
    | ⟨law, hlaw, hreq⟩ =>
      rw [← hreq] at hf
      exact (hWF.2.1 law hlaw).2 f hf

theorem basicFactRules_heads_bodies (bs allF : List Fluent)
    (hsub : ∀ f, f ∈ bs → f ∈ allF) (X : Valuation) :
    TheoryHeadsIn allF (basicFactRules bs X) ∧ TheoryBodiesIn allF (basicFactRules bs X) := by
  refine ⟨?_, ?_⟩
  · intro r hr l hh
    match (mem_map_iff _ bs r).mp hr with
    | ⟨g, hg, hreq⟩ =>
      rw [← hreq] at hh
      exact hsub g hg |> fun h => (congrArg Lit.fluent (Head.lit.inj hh)) ▸ h
  · intro r hr f hf
    match (mem_map_iff _ bs r).mp hr with
    | ⟨_, _, hreq⟩ =>
      rw [← hreq] at hf
      cases hf

theorem ordInertiaRules_heads_bodies (D : ActionDesc) (s : Valuation) :
    TheoryHeadsIn D.sig.allFluents (ordInertiaRules D s) ∧
    TheoryBodiesIn D.sig.allFluents (ordInertiaRules D s) := by
  refine ⟨?_, ?_⟩
  · intro r hr l hh
    match (mem_map_iff _ D.sig.basicFluents r).mp hr with
    | ⟨g, hg, hreq⟩ =>
      rw [← hreq] at hh
      have hgf : g = l.fluent := congrArg Lit.fluent (Head.lit.inj hh)
      rw [← hgf]
      exact (mem_append_iff _ _ g).mpr (Or.inl hg)
  · intro r hr f hf
    match (mem_map_iff _ D.sig.basicFluents r).mp hr with
    | ⟨g, hg, hreq⟩ =>
      rw [← hreq] at hf
      have hfg : f = g := by
        have hf' : f ∈ (Formula.ofLit ⟨g, s g⟩).fluents := hf
        unfold Formula.ofLit at hf'
        cases hsg : s g with
        | true =>
          rw [hsg] at hf'
          have hf1 : f ∈ [g] := hf'
          cases hf1 with | head => rfl | tail _ hm => cases hm
        | false =>
          rw [hsg] at hf'
          have hf1 : f ∈ [g] := hf'
          cases hf1 with | head => rfl | tail _ hm => cases hm
      rw [hfg]
      exact (mem_append_iff _ _ g).mpr (Or.inl hg)

private theorem ordDynamicRules_heads_bodies (D : ActionDesc) (hWF : WellFormedDesc D)
    (s : Valuation) (a : Action) :
    TheoryHeadsIn D.sig.allFluents (ordDynamicRules D s a) ∧
    TheoryBodiesIn D.sig.allFluents (ordDynamicRules D s a) := by
  refine ⟨?_, ?_⟩
  · intro r hr l hh
    match (mem_map_iff _ _ r).mp hr with
    | ⟨law, hlawf, hreq⟩ =>
      have hlaw := ((mem_filter_iff _ D.dynamicLaws law).mp hlawf).1
      rw [← hreq] at hh
      have hle : law.head = l := Head.lit.inj hh
      rw [← hle]
      exact (mem_append_iff _ _ _).mpr (Or.inl (hWF.2.2.1 law hlaw).1)
  · intro r hr f hf
    match (mem_map_iff _ _ r).mp hr with
    | ⟨law, hlawf, hreq⟩ =>
      have hlaw := ((mem_filter_iff _ D.dynamicLaws law).mp hlawf).1
      rw [← hreq] at hf
      exact (hWF.2.2.1 law hlaw).2.2.1 f hf

theorem union_allFluents_sameElems (s1 s2 : Signature) :
    SameElems (unionSig s1 s2).allFluents (s1.allFluents ++ s2.allFluents) := by
  intro f
  unfold unionSig Signature.allFluents
  rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
  constructor
  · intro h
    cases h with
    | inl hb => cases hb with
      | inl h1 => exact Or.inl (Or.inl h1)
      | inr h2 => exact Or.inr (Or.inl h2)
    | inr hd => cases hd with
      | inl h1 => exact Or.inl (Or.inr h1)
      | inr h2 => exact Or.inr (Or.inr h2)
  · intro h
    cases h with
    | inl h1 => cases h1 with
      | inl hb => exact Or.inl (Or.inl hb)
      | inr hd => exact Or.inr (Or.inl hd)
    | inr h2 => cases h2 with
      | inl hb => exact Or.inl (Or.inr hb)
      | inr hd => exact Or.inr (Or.inr hd)

theorem unionDesc_allFluents_sameElems (d1 d2 : ActionDesc) :
    SameElems (unionDesc d1 d2).sig.allFluents (d1.sig.allFluents ++ d2.sig.allFluents) :=
  union_allFluents_sameElems d1.sig d2.sig

theorem theoryHeads_append {D : List Fluent} {T1 T2 : CausalTheory}
    (h1 : TheoryHeadsIn D T1) (h2 : TheoryHeadsIn D T2) : TheoryHeadsIn D (T1 ++ T2) := by
  intro r hr l hh
  cases (mem_append_iff T1 T2 r).mp hr with
  | inl hr1 => exact h1 r hr1 l hh
  | inr hr2 => exact h2 r hr2 l hh

theorem theoryBodies_append {D : List Fluent} {T1 T2 : CausalTheory}
    (h1 : TheoryBodiesIn D T1) (h2 : TheoryBodiesIn D T2) : TheoryBodiesIn D (T1 ++ T2) := by
  intro r hr f hf
  cases (mem_append_iff T1 T2 r).mp hr with
  | inl hr1 => exact h1 r hr1 f hf
  | inr hr2 => exact h2 r hr2 f hf

theorem unionDesc_basic_disjoint_defined (d1 d2 : ActionDesc)
    (hWF1 : WellFormedDesc d1) (hWF2 : WellFormedDesc d2)
    (hCompat : Signature.compatible d1.sig d2.sig = true) :
    ∀ f, f ∈ (unionDesc d1 d2).sig.basicFluents → f ∉ (unionDesc d1 d2).sig.definedFluents := by
  unfold Signature.compatible at hCompat
  have hd12 := (listsDisjoint_iff _ _).mp (bool_and_left hCompat)
  have hd21 := (listsDisjoint_iff _ _).mp (bool_and_right hCompat)
  intro f hfb hfd
  cases (mem_append_iff d1.sig.basicFluents d2.sig.basicFluents f).mp hfb with
  | inl hb1 =>
    cases (mem_append_iff d1.sig.definedFluents d2.sig.definedFluents f).mp hfd with
    | inl hd1 => exact hWF1.1 f hb1 hd1
    | inr hd2 => exact hd12 f hb1 hd2
  | inr hb2 =>
    cases (mem_append_iff d1.sig.definedFluents d2.sig.definedFluents f).mp hfd with
    | inl hd1 => exact hd21 f hb2 hd1
    | inr hd2 => exact hWF2.1 f hb2 hd2

/-- **T3 (Lemma 1, Equation 9):** For an independent extension `m` of `K`, static closure
    over `K ∪ {m}` factors into the product of `Cl_K` and `Cl^M`. -/
theorem lem1_independent_closure_product (R : RATSystem) (K : List ModId) (m : ModId)
    (hInd : IsIndependentExt R K m) (X u : Valuation) :
    inClosureDesc (activeDesc R (K ++ [m])) X u ↔
    inClosureDesc (activeDesc R K) X u ∧ inClosureDesc (R.modOf m).desc X u := by
  let DK := activeDesc R K
  let M := R.modOf m
  have hWFK : WellFormedDesc DK := hInd.2.1
  have hWFM : WellFormedDesc M.desc := hInd.2.2.1
  have hDisjMK : ∀ f, f ∈ M.desc.sig.allFluents → f ∉ DK.sig.allFluents := hInd.2.2.2.1
  have hDisjKM : ∀ f, f ∈ DK.sig.allFluents → f ∉ M.desc.sig.allFluents :=
    fun f hK hM => hDisjMK f hM hK
  rw [activeDesc_append_singleton]
  have hRules : SameElems (stateTheoryDesc (unionDesc DK M.desc) X)
      (stateTheoryDesc DK X ++ stateTheoryDesc M.desc X) := by
    intro r
    unfold stateTheoryDesc unionDesc unionSig basicFactRules staticRules
    rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
    rw [mem_map_iff, mem_map_iff, mem_map_iff, mem_map_iff, mem_map_iff, mem_map_iff]
    constructor
    · intro h
      cases h with
      | inl hbf =>
        match hbf with
        | ⟨f, hf, hreq⟩ =>
          cases (mem_append_iff DK.sig.basicFluents M.desc.sig.basicFluents f).mp hf with
          | inl hfK => exact Or.inl (Or.inl ⟨f, hfK, hreq⟩)
          | inr hfM => exact Or.inr (Or.inl ⟨f, hfM, hreq⟩)
      | inr hst =>
        match hst with
        | ⟨law, hl, hreq⟩ =>
          cases (mem_append_iff DK.staticLaws M.desc.staticLaws law).mp hl with
          | inl hlK => exact Or.inl (Or.inr ⟨law, hlK, hreq⟩)
          | inr hlM => exact Or.inr (Or.inr ⟨law, hlM, hreq⟩)
    · intro h
      cases h with
      | inl hK => cases hK with
        | inl h1 => match h1 with | ⟨f, hfK, hreq⟩ => exact Or.inl ⟨f, (mem_append_iff _ _ f).mpr (Or.inl hfK), hreq⟩
        | inr h1 => match h1 with | ⟨law, hlK, hreq⟩ => exact Or.inr ⟨law, (mem_append_iff _ _ law).mpr (Or.inl hlK), hreq⟩
      | inr hM => cases hM with
        | inl h1 => match h1 with | ⟨f, hfM, hreq⟩ => exact Or.inl ⟨f, (mem_append_iff _ _ f).mpr (Or.inr hfM), hreq⟩
        | inr h1 => match h1 with | ⟨law, hlM, hreq⟩ => exact Or.inr ⟨law, (mem_append_iff _ _ law).mpr (Or.inr hlM), hreq⟩
  have hHeadsK : TheoryHeadsIn DK.sig.allFluents (stateTheoryDesc DK X) :=
    theoryHeads_append
      (basicFactRules_heads_bodies DK.sig.basicFluents DK.sig.allFluents
        (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) X).1
      (wf_heads_in_all DK hWFK).1
  have hHeadsM : TheoryHeadsIn M.desc.sig.allFluents (stateTheoryDesc M.desc X) :=
    theoryHeads_append
      (basicFactRules_heads_bodies M.desc.sig.basicFluents M.desc.sig.allFluents
        (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) X).1
      (wf_heads_in_all M.desc hWFM).1
  have hCEeq :
      IsCE (unionDesc DK M.desc).sig.allFluents (stateTheoryDesc (unionDesc DK M.desc) X) u ↔
      IsCE DK.sig.allFluents (stateTheoryDesc DK X) u ∧
      IsCE M.desc.sig.allFluents (stateTheoryDesc M.desc X) u := by
    rw [IsCE_congr_rules (unionDesc_allFluents_sameElems DK M.desc) hRules]
    exact IsCE_append_disjoint hDisjKM hHeadsK hHeadsM
  unfold inClosureDesc
  rw [hCEeq]
  constructor
  · intro ⟨hag, hK, hM⟩
    exact ⟨⟨fun f hf => hag f ((mem_append_iff _ _ f).mpr (Or.inl hf)), hK⟩,
           ⟨fun f hf => hag f ((mem_append_iff _ _ f).mpr (Or.inr hf)), hM⟩⟩
  · intro ⟨⟨hagK, hK⟩, ⟨hagM, hM⟩⟩
    refine ⟨?_, hK, hM⟩
    intro f hf
    cases (mem_append_iff DK.sig.basicFluents M.desc.sig.basicFluents f).mp hf with
    | inl hfK => exact hagK f hfK
    | inr hfM => exact hagM f hfM

theorem dynamicRulesRAT_nil_of_no_act (D D' : ActionDesc) (s : Valuation) (a : Action)
    (hNo : ∀ r, r ∈ D.dynamicLaws → r.act ≠ a) :
    dynamicRulesRAT D D' s a = [] := by
  unfold dynamicRulesRAT
  suffices ∀ laws : List DynamicLaw, (∀ r, r ∈ laws → r.act ≠ a) →
      laws.filter (fun r => decide (r.act = a) && r.afterCond.eval s && targetApplicable D' r) = [] by
    rw [this D.dynamicLaws hNo]
    rfl
  intro laws hsub
  induction laws with
  | nil => rfl
  | cons hd tl ih =>
    have hne : decide (hd.act = a) = false :=
      bool_eq_false_of_not_true (fun ht => hsub hd (List.Mem.head tl) (of_decide_eq_true ht))
    unfold List.filter
    rw [hne]
    exact ih (fun r hr => hsub r (List.Mem.tail hd hr))

theorem inertiaRulesRAT_union_left (D1 D2 : ActionDesc) (s : Valuation) :
    inertiaRulesRAT D1 (unionDesc D1 D2) s = ordInertiaRules D1 s := by
  unfold inertiaRulesRAT ordInertiaRules unionDesc unionSig
  suffices ∀ bs : List Fluent, (∀ f, f ∈ bs → f ∈ D1.sig.basicFluents) →
      bs.filter (fun f => containsNat (D1.sig.basicFluents ++ D2.sig.basicFluents) f) = bs by
    rw [this D1.sig.basicFluents (fun _ h => h)]
  intro bs hsub
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : containsNat (D1.sig.basicFluents ++ D2.sig.basicFluents) hd = true :=
      (containsNat_iff _ hd).mpr ((mem_append_iff _ _ hd).mpr (Or.inl (hsub hd (List.Mem.head tl))))
    unfold List.filter
    rw [hhd]
    exact congrArg (List.cons hd) (ih (fun f hf => hsub f (List.Mem.tail hd hf)))

/-- **T3 (Theorem 1(i)):** Loading an independent extension `m` preserves `F[K]` projections
    exactly onto `Succ^0_K(s)`. -/
theorem thm1_part1_independent_load_projection (R : RATSystem) (K : List ModId) (m : ModId)
    (hInd : IsIndependentExt R K m) (s : Valuation)
    (hAdm : isAdmissibleDesc (activeDesc R K) s)
    (hEna : isEnabledRAT R K (Action.load m) s = true) :
    ProjectionPreservedSpec (activeDesc R K).sig.allFluents
      (fun w => ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], w⟩)
      (InSucc0 R K s) := by
  let DK := activeDesc R K
  let M := R.modOf m
  have hmNotK : m ∉ K := hInd.1
  have hWFK : WellFormedDesc DK := hInd.2.1
  have hWFM : WellFormedDesc M.desc := hInd.2.2.1
  have hDisjMK : ∀ f, f ∈ M.desc.sig.allFluents → f ∉ DK.sig.allFluents := hInd.2.2.2.1
  have hDisjKM : ∀ f, f ∈ DK.sig.allFluents → f ∉ M.desc.sig.allFluents :=
    fun f hK hM => hDisjMK f hM hK
  have hNoDyn : ∀ r, r ∈ DK.dynamicLaws → r.act ≠ Action.load m := hInd.2.2.2.2.2.1
  have hNextEq : nextModules K (Action.load m) = K ++ [m] := by
    unfold nextModules
    dsimp only
    rw [(containsNat_false_iff K m).mpr hmNotK]
    rfl
  have hCompat : Signature.compatible DK.sig M.desc.sig = true := by
    unfold Signature.compatible
    rw [(listsDisjoint_iff _ _).mpr (fun f hfK hfM =>
          hDisjKM f ((mem_append_iff _ _ f).mpr (Or.inl hfK))
            ((mem_append_iff _ _ f).mpr (Or.inr hfM))),
        (listsDisjoint_iff _ _).mpr (fun f hfM hfK =>
          hDisjMK f ((mem_append_iff _ _ f).mpr (Or.inl hfM))
            ((mem_append_iff _ _ f).mpr (Or.inr hfK)))]
    rfl
  have hStepDecomp : ∀ (Y : List Lit) (w : Valuation), CompleteLitList M.desc.sig.basicFluents Y →
      (IsCE (activeDesc R (K ++ [m])).sig.allFluents
          (singleStepTheory R K s (Action.load m) (K ++ [m]) Y) w ↔
       InSucc0 R K s w ∧ IsCE M.desc.sig.allFluents (stateTheoryDesc M.desc (valOfLits Y)) w) := by
    intro Y w hY
    have hSameR : SameElems (singleStepTheory R K s (Action.load m) (K ++ [m]) Y)
        (succ0Theory DK s ++ stateTheoryDesc M.desc (valOfLits Y)) := by
      intro r
      unfold singleStepTheory succ0Theory stateTheoryDesc
      dsimp only
      rw [activeDesc_append_singleton,
          dynamicRulesRAT_nil_of_no_act DK (unionDesc DK M.desc) s (Action.load m) hNoDyn,
          inertiaRulesRAT_union_left DK M.desc s, List.append_nil]
      have hstU : staticRules (unionDesc DK M.desc) = staticRules DK ++ staticRules M.desc := by
        unfold staticRules unionDesc
        exact List.map_append
      rw [hstU]
      rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
      rw [initRules_sameElems_basicFactRules hY r]
      constructor
      · intro h
        cases h with
        | inl h1 => cases h1 with
          | inl h2 => cases h2 with
            | inl hK => exact Or.inl (Or.inl hK)
            | inr hM => exact Or.inr (Or.inr hM)
          | inr hin => exact Or.inl (Or.inr hin)
        | inr hbf => exact Or.inr (Or.inl hbf)
      · intro h
        cases h with
        | inl hK => cases hK with
          | inl hsK => exact Or.inl (Or.inl (Or.inl hsK))
          | inr hin => exact Or.inl (Or.inr hin)
        | inr hM => cases hM with
          | inl hbf => exact Or.inr hbf
          | inr hsM => exact Or.inl (Or.inl (Or.inr hsM))
    rw [activeDesc_append_singleton]
    rw [IsCE_congr_rules (unionDesc_allFluents_sameElems DK M.desc) hSameR]
    exact IsCE_append_disjoint hDisjKM
      (theoryHeads_append (wf_heads_in_all DK hWFK).1 (ordInertiaRules_heads_bodies DK s).1)
      (theoryHeads_append
        (basicFactRules_heads_bodies M.desc.sig.basicFluents M.desc.sig.allFluents
          (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) (valOfLits Y)).1
        (wf_heads_in_all M.desc hWFM).1)
  intro v
  constructor
  · intro ⟨w, hst, hag⟩
    have ⟨Y, hYmem, hCE⟩ := hst.2.2.2.2
    rw [combinedInit_load R K m hmNotK s] at hYmem
    have hYcomp := (hInd.2.2.2.2.2.2 s hAdm).2 Y hYmem |>.1
    have hSuccW : InSucc0 R K s w := ((hStepDecomp Y w hYcomp).mp hCE).1
    have hBodK : TheoryBodiesIn DK.sig.allFluents (succ0Theory DK s) :=
      theoryBodies_append (wf_heads_in_all DK hWFK).2 (ordInertiaRules_heads_bodies DK s).2
    exact (IsCE_congr_val hBodK hag).mp hSuccW
  · intro hvSucc0
    have ⟨Y, hYmem⟩ := (hInd.2.2.2.2.2.2 s hAdm).1
    have ⟨hYcomp, ⟨sM, hsMCl⟩⟩ := (hInd.2.2.2.2.2.2 s hAdm).2 Y hYmem
    let w := overrideOn M.desc.sig.allFluents v sM
    have hagK : AgreeOn DK.sig.allFluents w v := fun f hf =>
      overrideOn_not_mem M.desc.sig.allFluents v sM (hDisjKM f hf)
    have hagM : AgreeOn M.desc.sig.allFluents w sM := fun f hf =>
      overrideOn_mem M.desc.sig.allFluents v sM hf
    have hBodK : TheoryBodiesIn DK.sig.allFluents (succ0Theory DK s) :=
      theoryBodies_append (wf_heads_in_all DK hWFK).2 (ordInertiaRules_heads_bodies DK s).2
    have hBodM : TheoryBodiesIn M.desc.sig.allFluents (stateTheoryDesc M.desc (valOfLits Y)) :=
      theoryBodies_append
        (basicFactRules_heads_bodies M.desc.sig.basicFluents M.desc.sig.allFluents
          (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) (valOfLits Y)).2
        (wf_heads_in_all M.desc hWFM).2
    have hCEw : IsCE (activeDesc R (K ++ [m])).sig.allFluents
        (singleStepTheory R K s (Action.load m) (K ++ [m]) Y) w :=
      (hStepDecomp Y w hYcomp).mpr
        ⟨(IsCE_congr_val hBodK (agreeOn_symm hagK)).mp hvSucc0,
         (IsCE_congr_val hBodM (agreeOn_symm hagM)).mp hsMCl.2⟩
    have hYbas : InitInBasic (activeDesc R (K ++ [m])) Y := by
      intro l hl
      rw [activeDesc_append_singleton]
      exact (mem_append_iff _ _ _).mpr (Or.inr (hYcomp.1 l hl))
    have hDisjBD := unionDesc_basic_disjoint_defined DK M.desc hWFK hWFM hCompat
    have hAdmW : isAdmissibleDesc (activeDesc R (K ++ [m])) w :=
      admissible_of_singleStep_IsCE R K (K ++ [m]) s w (Action.load m) Y
        (by rw [activeDesc_append_singleton]; exact hDisjBD) hYbas hCEw
    refine ⟨w, ⟨hAdm, hAdmW, hEna, hNextEq.symm, Y, ?_, hCEw⟩, hagK⟩
    rw [combinedInit_load R K m hmNotK s]
    exact hYmem

/-- **T3 (Theorem 1(ii)):** With an independent extension `m` loaded, every non-reconfiguring
    action `a ∈ A[K] \ A^r` preserves exact `F[K]` successor projections. -/
theorem thm1_part2_independent_action_projection (R : RATSystem) (K : List ModId) (m : ModId)
    (hInd : IsIndependentExt R K m) (s u : Valuation)
    (hAdmS : isAdmissibleDesc (activeDesc R K) s)
    (hAdmU : isAdmissibleDesc (activeDesc R (K ++ [m])) u)
    (hAgUS : AgreeOn (activeDesc R K).sig.allFluents u s)
    (aid : ActionId) (hActK : Action.ord aid ∈ (activeDesc R K).sig.actions) :
    ProjectionPreservedSpec (activeDesc R K).sig.allFluents
      (fun w => ratStep R ⟨K ++ [m], u⟩ (Action.ord aid) ⟨K ++ [m], w⟩)
      (fun v => ratStep R ⟨K, s⟩ (Action.ord aid) ⟨K, v⟩) := by
  let DK := activeDesc R K
  let M := R.modOf m
  let a := Action.ord aid
  have hWFK : WellFormedDesc DK := hInd.2.1
  have hWFM : WellFormedDesc M.desc := hInd.2.2.1
  have hDisjMK : ∀ f, f ∈ M.desc.sig.allFluents → f ∉ DK.sig.allFluents := hInd.2.2.2.1
  have hDisjKM : ∀ f, f ∈ DK.sig.allFluents → f ∉ M.desc.sig.allFluents :=
    fun f hK hM => hDisjMK f hM hK
  have hActDisj : ∀ act, act ∈ M.desc.sig.actions → act ∉ DK.sig.actions := hInd.2.2.2.2.1
  have hNotActM : a ∉ M.desc.sig.actions := fun hm => hActDisj a hm hActK
  have hCompat : Signature.compatible DK.sig M.desc.sig = true := by
    unfold Signature.compatible
    rw [(listsDisjoint_iff _ _).mpr (fun f hfK hfM =>
          hDisjKM f ((mem_append_iff _ _ f).mpr (Or.inl hfK))
            ((mem_append_iff _ _ f).mpr (Or.inr hfM))),
        (listsDisjoint_iff _ _).mpr (fun f hfM hfK =>
          hDisjMK f ((mem_append_iff _ _ f).mpr (Or.inl hfM))
            ((mem_append_iff _ _ f).mpr (Or.inr hfK)))]
    rfl
  have hWFU : WellFormedDesc (unionDesc DK M.desc) := by
    refine ⟨unionDesc_basic_disjoint_defined DK M.desc hWFK hWFM hCompat, ?_, ?_, ?_⟩
    · intro r hr
      cases (mem_append_iff DK.staticLaws M.desc.staticLaws r).mp hr with
      | inl hrK =>
        exact ⟨fun l hl => (union_allFluents_sameElems DK.sig M.desc.sig l.fluent).mpr
                ((mem_append_iff _ _ _).mpr (Or.inl ((hWFK.2.1 r hrK).1 l hl))),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                ((mem_append_iff _ _ _).mpr (Or.inl ((hWFK.2.1 r hrK).2 f hf)))⟩
      | inr hrM =>
        exact ⟨fun l hl => (union_allFluents_sameElems DK.sig M.desc.sig l.fluent).mpr
                ((mem_append_iff _ _ _).mpr (Or.inr ((hWFM.2.1 r hrM).1 l hl))),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                ((mem_append_iff _ _ _).mpr (Or.inr ((hWFM.2.1 r hrM).2 f hf)))⟩
    · intro r hr
      cases (mem_append_iff DK.dynamicLaws M.desc.dynamicLaws r).mp hr with
      | inl hrK =>
        exact ⟨(mem_append_iff _ _ _).mpr (Or.inl (hWFK.2.2.1 r hrK).1),
               (mem_append_iff _ _ _).mpr (Or.inl (hWFK.2.2.1 r hrK).2.1),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inl ((hWFK.2.2.1 r hrK).2.2.1 f hf))),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inl ((hWFK.2.2.1 r hrK).2.2.2 f hf)))⟩
      | inr hrM =>
        exact ⟨(mem_append_iff _ _ _).mpr (Or.inr (hWFM.2.2.1 r hrM).1),
               (mem_append_iff _ _ _).mpr (Or.inr (hWFM.2.2.1 r hrM).2.1),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inr ((hWFM.2.2.1 r hrM).2.2.1 f hf))),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inr ((hWFM.2.2.1 r hrM).2.2.2 f hf)))⟩
    · intro r hr
      cases (mem_append_iff DK.nonExecLaws M.desc.nonExecLaws r).mp hr with
      | inl hrK =>
        exact ⟨(mem_append_iff _ _ _).mpr (Or.inl (hWFK.2.2.2 r hrK).1),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inl ((hWFK.2.2.2 r hrK).2 f hf)))⟩
      | inr hrM =>
        exact ⟨(mem_append_iff _ _ _).mpr (Or.inr (hWFM.2.2.2 r hrM).1),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inr ((hWFM.2.2.2 r hrM).2 f hf)))⟩
  have hEnaEq : isEnabledDesc (unionDesc DK M.desc) a u = isEnabledDesc DK a s := by
    have hInU : containsAct (unionDesc DK M.desc).sig.actions a = true :=
      (containsAct_iff _ a).mpr ((mem_append_iff _ _ a).mpr (Or.inl hActK))
    have hInK : containsAct DK.sig.actions a = true := (containsAct_iff _ a).mpr hActK
    have hBlkEq : isBlockedDesc (unionDesc DK M.desc) a u = isBlockedDesc DK a s := by
      cases hb : isBlockedDesc DK a s with
      | true =>
        match (any_eq_true_iff _ DK.nonExecLaws).mp hb with
        | ⟨r, hrK, hrc⟩ =>
          have hact : r.act = a := of_decide_eq_true (bool_and_left hrc)
          have hevS : r.cond.eval s = true := bool_and_right hrc
          have hevU : r.cond.eval u = true := by
            rw [Formula.eval_congr_on_fluents r.cond u s
              (fun f hf => hAgUS f ((hWFK.2.2.2 r hrK).2 f hf))]
            exact hevS
          apply (any_eq_true_iff _ (unionDesc DK M.desc).nonExecLaws).mpr
          exact ⟨r, (mem_append_iff _ _ r).mpr (Or.inl hrK), by rw [decide_eq_true hact, hevU]; rfl⟩
      | false =>
        apply (any_eq_false_iff _ (unionDesc DK M.desc).nonExecLaws).mpr
        intro r hr
        cases (mem_append_iff DK.nonExecLaws M.desc.nonExecLaws r).mp hr with
        | inl hrK =>
          have hfs := (any_eq_false_iff _ DK.nonExecLaws).mp hb r hrK
          have hev : r.cond.eval u = r.cond.eval s :=
            Formula.eval_congr_on_fluents r.cond u s (fun f hf => hAgUS f ((hWFK.2.2.2 r hrK).2 f hf))
          rw [hev]; exact hfs
        | inr hrM =>
          have hne : decide (r.act = a) = false :=
            bool_eq_false_of_not_true (fun hd => hNotActM ((of_decide_eq_true hd) ▸ (hWFM.2.2.2 r hrM).1))
          rw [hne]; rfl
    unfold isEnabledDesc
    rw [hInU, hInK, hBlkEq]
  have hStepDecomp : ∀ w : Valuation,
      IsCE (unionDesc DK M.desc).sig.allFluents (ordStepTheory (unionDesc DK M.desc) u a) w ↔
      IsCE DK.sig.allFluents (ordStepTheory DK s a) w ∧
      IsCE M.desc.sig.allFluents (succ0Theory M.desc u) w := by
    intro w
    have hNoDynM : ordDynamicRules M.desc u a = [] := by
      unfold ordDynamicRules
      suffices ∀ laws : List DynamicLaw, (∀ r, r ∈ laws → r.act ≠ a) →
          laws.filter (fun r => decide (r.act = a) && r.afterCond.eval u) = [] by
        rw [this M.desc.dynamicLaws (fun r hr heq => hNotActM (heq ▸ (hWFM.2.2.1 r hr).2.1))]
        rfl
      intro laws hsub
      induction laws with
      | nil => rfl
      | cons hd tl ih =>
        have hne : decide (hd.act = a) = false :=
          bool_eq_false_of_not_true (fun ht => hsub hd (List.Mem.head tl) (of_decide_eq_true ht))
        unfold List.filter
        rw [hne]
        exact ih (fun r hr => hsub r (List.Mem.tail hd hr))
    have hDynKeq : ordDynamicRules DK u a = ordDynamicRules DK s a := by
      unfold ordDynamicRules
      suffices ∀ laws : List DynamicLaw,
          (∀ r, r ∈ laws → ∀ f, f ∈ r.afterCond.fluents → f ∈ DK.sig.allFluents) →
          laws.filter (fun r => decide (r.act = a) && r.afterCond.eval u) =
          laws.filter (fun r => decide (r.act = a) && r.afterCond.eval s) by
        rw [this DK.dynamicLaws (fun r hr => (hWFK.2.2.1 r hr).2.2.2)]
      intro laws hsub
      induction laws with
      | nil => rfl
      | cons hd tl ih =>
        have hev : hd.afterCond.eval u = hd.afterCond.eval s :=
          Formula.eval_congr_on_fluents hd.afterCond u s
            (fun f hf => hAgUS f (hsub hd (List.Mem.head tl) f hf))
        unfold List.filter
        rw [hev]
        cases (decide (hd.act = a) && hd.afterCond.eval s) with
        | true => exact congrArg (List.cons hd) (ih (fun r hr => hsub r (List.Mem.tail hd hr)))
        | false => exact ih (fun r hr => hsub r (List.Mem.tail hd hr))
    have hInKeq : ordInertiaRules DK u = ordInertiaRules DK s := by
      unfold ordInertiaRules
      suffices ∀ bs : List Fluent, (∀ f, f ∈ bs → f ∈ DK.sig.allFluents) →
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, u f⟩) (Formula.ofLit ⟨f, u f⟩)) =
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, s f⟩) (Formula.ofLit ⟨f, s f⟩)) by
        exact this DK.sig.basicFluents (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf))
      intro bs hsub
      induction bs with
      | nil => rfl
      | cons hd tl ih =>
        have heq : u hd = s hd := hAgUS hd (hsub hd (List.Mem.head tl))
        show CausalRule.mk (Head.lit ⟨hd, u hd⟩) (Formula.ofLit ⟨hd, u hd⟩) :: _ =
             CausalRule.mk (Head.lit ⟨hd, s hd⟩) (Formula.ofLit ⟨hd, s hd⟩) :: _
        rw [heq, ih (fun f hf => hsub f (List.Mem.tail hd hf))]
    have hSameR : SameElems (ordStepTheory (unionDesc DK M.desc) u a)
        (ordStepTheory DK s a ++ succ0Theory M.desc u) := by
      intro r
      unfold ordStepTheory succ0Theory
      have hstU : staticRules (unionDesc DK M.desc) = staticRules DK ++ staticRules M.desc := by
        unfold staticRules unionDesc; exact List.map_append
      have hdyU : ordDynamicRules (unionDesc DK M.desc) u a = ordDynamicRules DK s a := by
        unfold ordDynamicRules unionDesc
        rw [filter_append, List.map_append]
        show ordDynamicRules DK u a ++ ordDynamicRules M.desc u a = ordDynamicRules DK s a
        rw [hDynKeq, hNoDynM, List.append_nil]
      have hinU : ordInertiaRules (unionDesc DK M.desc) u = ordInertiaRules DK s ++ ordInertiaRules M.desc u := by
        unfold ordInertiaRules unionDesc unionSig
        rw [List.map_append]
        show ordInertiaRules DK u ++ ordInertiaRules M.desc u = _
        rw [hInKeq]
        rfl
      rw [hstU, hdyU, hinU]
      rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff,
          mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
      constructor
      · intro h
        cases h with
        | inl h1 => cases h1 with
          | inl h2 => cases h2 with
            | inl hK => exact Or.inl (Or.inl (Or.inl hK))
            | inr hM => exact Or.inr (Or.inl hM)
          | inr hdK => exact Or.inl (Or.inl (Or.inr hdK))
        | inr hin => cases hin with
          | inl hiK => exact Or.inl (Or.inr hiK)
          | inr hiM => exact Or.inr (Or.inr hiM)
      · intro h
        cases h with
        | inl hK => cases hK with
          | inl h1 => cases h1 with
            | inl hsK => exact Or.inl (Or.inl (Or.inl hsK))
            | inr hdK => exact Or.inl (Or.inr hdK)
          | inr hiK => exact Or.inr (Or.inl hiK)
        | inr hM => cases hM with
          | inl hsM => exact Or.inl (Or.inl (Or.inr hsM))
          | inr hiM => exact Or.inr (Or.inr hiM)
    rw [IsCE_congr_rules (unionDesc_allFluents_sameElems DK M.desc) hSameR]
    exact IsCE_append_disjoint hDisjKM
      (theoryHeads_append
        (theoryHeads_append (wf_heads_in_all DK hWFK).1 (ordDynamicRules_heads_bodies DK hWFK s a).1)
        (ordInertiaRules_heads_bodies DK s).1)
      (theoryHeads_append (wf_heads_in_all M.desc hWFM).1 (ordInertiaRules_heads_bodies M.desc u).1)
  have hAdmM_u : isAdmissibleDesc M.desc u :=
    ((lem1_independent_closure_product R K m hInd u u).mp hAdmU).2
  have hBodK : TheoryBodiesIn DK.sig.allFluents (ordStepTheory DK s a) :=
    theoryBodies_append
      (theoryBodies_append (wf_heads_in_all DK hWFK).2 (ordDynamicRules_heads_bodies DK hWFK s a).2)
      (ordInertiaRules_heads_bodies DK s).2
  have hBodM : TheoryBodiesIn M.desc.sig.allFluents (succ0Theory M.desc u) :=
    theoryBodies_append (wf_heads_in_all M.desc hWFM).2 (ordInertiaRules_heads_bodies M.desc u).2
  intro v
  constructor
  · intro ⟨w, hstU, hag⟩
    have hOrdU := ((prop1_fixed_module_equiv R (K ++ [m]) (K ++ [m])
      (by rw [activeDesc_append_singleton]; exact hWFU) u w aid).mp hstU).2
    rw [activeDesc_append_singleton] at hOrdU
    have hEnaK : isEnabledDesc DK a s = true := by rw [← hEnaEq]; exact hOrdU.2.2.1
    have hCEK_w : IsCE DK.sig.allFluents (ordStepTheory DK s a) w := ((hStepDecomp w).mp hOrdU.2.2.2).1
    have hCEK_v : IsCE DK.sig.allFluents (ordStepTheory DK s a) v := (IsCE_congr_val hBodK hag).mp hCEK_w
    have hAdmV : isAdmissibleDesc DK v := by
      have hSingle : IsCE DK.sig.allFluents (singleStepTheory R K s a K []) v := by
        rw [singleStepTheory_self_eq_ord R K hWFK s a]; exact hCEK_v
      exact admissible_of_singleStep_IsCE R K K s v a [] hWFK.1 (fun _ hx => by cases hx) hSingle
    exact (prop1_fixed_module_equiv R K K hWFK s v aid).mpr ⟨rfl, hAdmS, hAdmV, hEnaK, hCEK_v⟩
  · intro hstK
    have hOrdK := ((prop1_fixed_module_equiv R K K hWFK s v aid).mp hstK).2
    let w := overrideOn M.desc.sig.allFluents v u
    have hagK : AgreeOn DK.sig.allFluents w v := fun f hf =>
      overrideOn_not_mem M.desc.sig.allFluents v u (hDisjKM f hf)
    have hagM : AgreeOn M.desc.sig.allFluents w u := fun f hf =>
      overrideOn_mem M.desc.sig.allFluents v u hf
    have hCEU_w : IsCE (unionDesc DK M.desc).sig.allFluents (ordStepTheory (unionDesc DK M.desc) u a) w :=
      (hStepDecomp w).mpr
        ⟨(IsCE_congr_val hBodK (agreeOn_symm hagK)).mp hOrdK.2.2.2,
         (IsCE_congr_val hBodM (agreeOn_symm hagM)).mp (self_in_Succ0 M.desc u hAdmM_u)⟩
    have hAdmW : isAdmissibleDesc (activeDesc R (K ++ [m])) w := by
      have hSingle : IsCE (activeDesc R (K ++ [m])).sig.allFluents
          (singleStepTheory R (K ++ [m]) u a (K ++ [m]) []) w := by
        rw [singleStepTheory_self_eq_ord R (K ++ [m])
          (by rw [activeDesc_append_singleton]; exact hWFU) u a]
        rw [activeDesc_append_singleton]
        exact hCEU_w
      exact admissible_of_singleStep_IsCE R (K ++ [m]) (K ++ [m]) u w a []
        (by rw [activeDesc_append_singleton]; exact hWFU.1) (fun _ hx => by cases hx) hSingle
    have hEnaU : isEnabledDesc (unionDesc DK M.desc) a u = true := by rw [hEnaEq]; exact hOrdK.2.2.1
    refine ⟨w, (prop1_fixed_module_equiv R (K ++ [m]) (K ++ [m])
      (by rw [activeDesc_append_singleton]; exact hWFU) u w aid).mpr ⟨rfl, ?_⟩, hagK⟩
    rw [activeDesc_append_singleton] at hAdmU hAdmW ⊢
    exact ⟨hAdmU, hAdmW, hEnaU, hCEU_w⟩

/-! ### T3 Sharpness Witness (Section 5.3): Shared-Interface Policy Module Blocker -/

/-- Sec. 5.3 counterexample: core has basic fluent `0` (`taskDone`); policy module `0`
    reads `taskDone` and adds static constraint `caused ⊥ if taskDone`. -/
def sec53PolicySystem : RATSystem :=
  { modules := [0]
    core :=
      { sig := { basicFluents := [0], definedFluents := [], actions := [Action.load 0, Action.unload 0] }
        staticLaws := []
        dynamicLaws := []
        nonExecLaws := [] }
    modOf := fun _ =>
      { id := 0
        desc :=
          { sig := { basicFluents := [0], definedFluents := [], actions := [] }
            staticLaws := [⟨Head.bot, Formula.atom 0⟩]
            dynamicLaws := []
            nonExecLaws := [] }
        initFn := fun _ => [[]] } }

/-- **T3 Sharpness Witness (Sec. 5.3):** Loading policy module `P` from `{taskDone}` is enabled
    and `Succ^0` is nonempty, yet `load(P)` has ZERO successors because `caused ⊥ if taskDone`
    forbids `{taskDone}` while inertia cannot support `{¬taskDone}`. -/
theorem t3_sec53_shared_policy_counterexample :
    isEnabledRAT sec53PolicySystem [] (Action.load 0) (fun _ => true) = true ∧
    InSucc0 sec53PolicySystem [] (fun _ => true) (fun _ => true) ∧
    ∀ w : Valuation, ¬ ratStep sec53PolicySystem ⟨[], fun _ => true⟩ (Action.load 0) ⟨[0], w⟩ := by
  refine ⟨rfl, (isCE_iff_IsCE _ _ _).mp (by decide), ?_⟩
  intro w hst
  have ⟨Y, hYmem, hCE⟩ := hst.2.2.2.2
  have hYnil : Y = [] := by
    cases hYmem with
    | head => rfl
    | tail _ hm => cases hm
  subst Y
  have hbot : Formula.eval w (Formula.atom 0) = false := by
    have hmem : CausalRule.mk Head.bot (Formula.atom 0) ∈
        singleStepTheory sec53PolicySystem [] (fun _ => true) (Action.load 0) [0] [] :=
      List.Mem.head _
    exact hCE.1 _ hmem rfl
  have hwf : w 0 = false := hbot
  have ⟨⟨r, hr, hh, _⟩, _⟩ := hCE.2 0 (List.Mem.head [0])
  have hh' : r.head = Head.lit ⟨0, false⟩ :=
    Eq.trans hh (congrArg (fun b => Head.lit ⟨0, b⟩) hwf)
  cases hr with
  | head => exact Head.noConfusion hh'
  | tail _ hr2 =>
    cases hr2 with
    | head => exact Bool.noConfusion (congrArg Lit.pos (Head.lit.inj hh'))
    | tail _ hr3 => cases hr3

/-! ### T4: Theorem 2 (Read-Only Shared-Interface Extension, Section 5.4) -/

/-- Private basic fluents `P = F^b(M) \ F0` and private defined fluents `Q = F^d(M) \ F0`. -/
def roPrivateBasic (DK M : ActionDesc) : List Fluent :=
  M.sig.basicFluents.filter (fun f => !(containsNat DK.sig.allFluents f))

def roPrivateDefined (DK M : ActionDesc) : List Fluent :=
  M.sig.definedFluents.filter (fun f => !(containsNat DK.sig.allFluents f))

/-- Constructive extension `ext_M(v, Y)` (Section 5.4): applies `Y` on `P`, then evaluates
    defined fluents `q_1, ..., q_m` in topological order `qOrd`. -/
def evalDefinedFold (M : ActionDesc) (v : Valuation) : List Fluent → Valuation
  | [] => v
  | q :: rest =>
    let b := reductHasLit (staticRules M) v ⟨q, true⟩
    evalDefinedFold M (setVal v q b) rest

def extM (M : ActionDesc) (qOrd : List Fluent) (v : Valuation) (Y : List Lit) : Valuation :=
  evalDefinedFold M (applyLits v Y) qOrd

/-- Section 5.4 Conditions (i)-(iv) for a read-only extension `m` over active set `K`. -/
def IsReadOnlyExt (R : RATSystem) (K : List ModId) (m : ModId) (qOrd : List Fluent) : Prop :=
  let DK := activeDesc R K
  let M := R.modOf m
  let F0 := DK.sig.allFluents
  let P := roPrivateBasic DK M.desc
  let Q := roPrivateDefined DK M.desc
  m ∉ K ∧
  WellFormedDesc DK ∧
  WellFormedDesc M.desc ∧
  Signature.compatible DK.sig M.desc.sig = true ∧
  NoDupFluents qOrd ∧
  SameElems qOrd Q ∧
  -- (i) Static laws determine Q in stratified order with |H_i(X)| = 1 and zero ⊥ / F0 / P heads
  (∀ r, r ∈ M.desc.staticLaws → ∃ l, r.head = Head.lit l ∧ l.fluent ∈ Q) ∧
  (∀ (i : Nat) (hi : i < qOrd.length), ∀ r, r ∈ M.desc.staticLaws →
    ∀ l, r.head = Head.lit l → l.fluent = qOrd[i] →
    ∀ f, f ∈ r.cond.fluents → f ∈ F0 ∨ f ∈ P ∨ f ∈ qOrd.take i) ∧
  (∀ (i : Nat) (hi : i < qOrd.length) (X : Valuation),
    reductHasLit (staticRules M.desc) X ⟨qOrd[i], true⟩ ≠
    reductHasLit (staticRules M.desc) X ⟨qOrd[i], false⟩) ∧
  -- (ii) Dynamic laws have heads in P, precondition-only on A0, and consistent effects E_a(u)
  (∀ r, r ∈ M.desc.dynamicLaws → r.head.fluent ∈ P) ∧
  (∀ r, r ∈ M.desc.dynamicLaws → r.act ∈ DK.sig.actions → r.act.isReconf = false → r.ifCond = Formula.top) ∧
  (∀ (a : Action), a ∈ DK.sig.actions → a.isReconf = false → ∀ (u : Valuation) (p : Fluent),
    p ∈ P → ¬ (reductHasLit (ordDynamicRules M.desc u a) u ⟨p, true⟩ = true ∧
               reductHasLit (ordDynamicRules M.desc u a) u ⟨p, false⟩ = true)) ∧
  -- (iii) No nonexecutability law of M blocks any non-reconfiguring action in A0
  (∀ r, r ∈ M.desc.nonExecLaws → ∀ aid, r.act = Action.ord aid → Action.ord aid ∉ DK.sig.actions) ∧
  -- (iv) Nonempty complete initializer on P
  (∀ s, isAdmissibleDesc DK s →
    (∃ Y, Y ∈ M.initFn s) ∧ (∀ Y, Y ∈ M.initFn s → CompleteLitList P Y))

private theorem applyLits_not_mem (v : Valuation) :
    ∀ (Y : List Lit) (f : Fluent), (∀ l, l ∈ Y → l.fluent ≠ f) → applyLits v Y f = v f
  | [], _, _ => rfl
  | l :: rest, f, h => by
    unfold applyLits
    have hne : decide (f = l.fluent) = false :=
      bool_eq_false_of_not_true (fun ht => h l (List.Mem.head rest) (of_decide_eq_true ht).symm)
    rw [hne]
    exact applyLits_not_mem v rest f (fun x hx => h x (List.Mem.tail l hx))

private theorem applyLits_of_complete {dom : List Fluent} {Y : List Lit}
    (hY : CompleteLitList dom Y) (v : Valuation) {f : Fluent} (hf : f ∈ dom) :
    applyLits v Y f = valOfLits Y f := by
  have hstep : ∀ (xs : List Lit),
      (∀ l, l ∈ xs → l.fluent = f → l.pos = valOfLits Y f) →
      (∃ l, l ∈ xs ∧ l.fluent = f) →
      applyLits v xs f = valOfLits Y f := by
    intro xs
    induction xs with
    | nil => intro _ ⟨_, hx, _⟩; cases hx
    | cons hd tl ih =>
      intro hall hex
      unfold applyLits
      cases hdec : decide (f = hd.fluent) with
      | true => exact hall hd (List.Mem.head tl) (of_decide_eq_true hdec).symm
      | false =>
        have hne : hd.fluent ≠ f := fun heq => by
          have ht : decide (f = hd.fluent) = true := decide_eq_true heq.symm
          rw [ht] at hdec; exact Bool.noConfusion hdec
        have hexTl : ∃ l, l ∈ tl ∧ l.fluent = f := by
          match hex with
          | ⟨l, hl, hlf⟩ =>
            cases hl with
            | head => exact False.elim (hne hlf)
            | tail _ htl => exact ⟨l, htl, hlf⟩
        exact ih (fun l hl => hall l (List.Mem.tail hd hl)) hexTl
  apply hstep Y
  · intro l hl hlf
    have hmem : ⟨f, l.pos⟩ ∈ Y := by rw [← hlf]; exact hl
    exact ((valOfLits_mem_iff hY hf l.pos).mp hmem).symm
  · exact ⟨⟨f, valOfLits Y f⟩, (valOfLits_mem_iff hY hf (valOfLits Y f)).mpr rfl, rfl⟩

private theorem evalDefinedFold_not_mem (M : ActionDesc) (v : Valuation) :
    ∀ (qs : List Fluent) (f : Fluent), f ∉ qs → evalDefinedFold M v qs f = v f
  | [], _, _ => rfl
  | q :: rest, f, hnot => by
    unfold evalDefinedFold
    have hne : f ≠ q := fun heq => hnot (heq ▸ List.Mem.head rest)
    have hnotR : f ∉ rest := fun h => hnot (List.Mem.tail q h)
    rw [evalDefinedFold_not_mem M _ rest f hnotR, setVal_ne v hne]

private theorem evalDefinedFold_append (M : ActionDesc) (v : Valuation) (xs ys : List Fluent) :
    evalDefinedFold M v (xs ++ ys) = evalDefinedFold M (evalDefinedFold M v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons hd tl ih => exact ih (setVal v hd (reductHasLit (staticRules M) v ⟨hd, true⟩))

theorem extM_agrees_F0 (R : RATSystem) (K : List ModId) (m : ModId) (qOrd : List Fluent)
    (hRO : IsReadOnlyExt R K m qOrd) (v : Valuation) (Y : List Lit)
    (hY : CompleteLitList (roPrivateBasic (activeDesc R K) (R.modOf m).desc) Y) :
    AgreeOn (activeDesc R K).sig.allFluents (extM (R.modOf m).desc qOrd v Y) v := by
  let DK := activeDesc R K
  let M := R.modOf m
  intro f hf
  unfold extM
  have hfNotQ : f ∉ qOrd := by
    intro hq
    have hfq := (hRO.2.2.2.2.2.1 f).mp hq
    have hnf := ((mem_filter_iff _ _ f).mp hfq).2
    rw [(containsNat_iff DK.sig.allFluents f).mpr hf] at hnf
    exact Bool.noConfusion hnf
  rw [evalDefinedFold_not_mem M.desc _ qOrd f hfNotQ]
  apply applyLits_not_mem v Y f
  intro l hl hlf
  have hlP := hY.1 l hl
  have hnf := ((mem_filter_iff _ _ l.fluent).mp hlP).2
  rw [hlf, (containsNat_iff DK.sig.allFluents f).mpr hf] at hnf
  exact Bool.noConfusion hnf

theorem extM_agrees_P (R : RATSystem) (K : List ModId) (m : ModId) (qOrd : List Fluent)
    (hRO : IsReadOnlyExt R K m qOrd) (v : Valuation) (Y : List Lit)
    (hY : CompleteLitList (roPrivateBasic (activeDesc R K) (R.modOf m).desc) Y) :
    AgreeOn (roPrivateBasic (activeDesc R K) (R.modOf m).desc)
      (extM (R.modOf m).desc qOrd v Y) (valOfLits Y) := by
  let DK := activeDesc R K
  let M := R.modOf m
  intro f hfP
  have hfB : f ∈ M.desc.sig.basicFluents := ((mem_filter_iff _ _ f).mp hfP).1
  have hfNotQ : f ∉ qOrd := by
    intro hq
    have hfq := ((mem_filter_iff _ _ f).mp ((hRO.2.2.2.2.2.1 f).mp hq)).1
    exact hRO.2.2.1.1 f hfB hfq
  unfold extM
  rw [evalDefinedFold_not_mem M.desc _ qOrd f hfNotQ]
  exact applyLits_of_complete hY v hfP

private theorem extM_isCE_Q (R : RATSystem) (K : List ModId) (m : ModId) (qOrd : List Fluent)
    (hRO : IsReadOnlyExt R K m qOrd) (v : Valuation) (Y : List Lit)
    (_hY : CompleteLitList (roPrivateBasic (activeDesc R K) (R.modOf m).desc) Y) :
    IsCE (roPrivateDefined (activeDesc R K) (R.modOf m).desc)
      (staticRules (R.modOf m).desc) (extM (R.modOf m).desc qOrd v Y) := by
  let DK := activeDesc R K
  let M := R.modOf m
  let u0 := applyLits v Y
  let u := extM M.desc qOrd v Y
  have hStQ := hRO.2.2.2.2.2.2.1
  have hDep := hRO.2.2.2.2.2.2.2.1
  have hCard := hRO.2.2.2.2.2.2.2.2.1
  have hND := hRO.2.2.2.2.1
  have hSameQ := hRO.2.2.2.2.2.1
  have hStep : ∀ (k : Nat) (hk : k < qOrd.length),
      let uk := evalDefinedFold M.desc u0 (qOrd.take k)
      AgreeOn (DK.sig.allFluents ++ roPrivateBasic DK M.desc ++ qOrd.take k) u uk ∧
      u qOrd[k] = reductHasLit (staticRules M.desc) uk ⟨qOrd[k], true⟩ := by
    intro k hk
    let uk := evalDefinedFold M.desc u0 (qOrd.take k)
    have hTail : qOrd = qOrd.take k ++ (qOrd[k] :: qOrd.drop (k + 1)) := by
      have h1 : qOrd.take (k + 1) ++ qOrd.drop (k + 1) = qOrd := List.take_append_drop (k + 1) qOrd
      rw [take_succ_eq_append qOrd k hk, List.append_assoc] at h1
      exact h1.symm
    have hUeq : u = evalDefinedFold M.desc (setVal uk qOrd[k] (reductHasLit (staticRules M.desc) uk ⟨qOrd[k], true⟩)) (qOrd.drop (k + 1)) :=
      Eq.trans (congrArg (evalDefinedFold M.desc u0) hTail) (evalDefinedFold_append M.desc u0 (qOrd.take k) (qOrd[k] :: qOrd.drop (k + 1)))
    have hNotInDrop : ∀ x, x ∈ DK.sig.allFluents ++ roPrivateBasic DK M.desc ++ qOrd.take k → x ∉ qOrd.drop (k + 1) := by
      intro x hx hdrop
      have ⟨j, hj, hxj⟩ := (mem_iff_exists_getElem (qOrd.drop (k + 1)) x).mp hdrop
      have hlt : k + 1 + j < qOrd.length := by
        rw [List.length_drop] at hj
        exact Nat.add_comm j (k + 1) ▸ Nat.add_lt_of_lt_sub hj
      have hget : qOrd[k + 1 + j] = x := by
        rw [← hxj]
        exact List.getElem_drop.symm
      have hxQ : x ∈ roPrivateDefined DK M.desc :=
        (hSameQ x).mp ((mem_iff_exists_getElem qOrd x).mpr ⟨k + 1 + j, hlt, hget⟩)
      cases (mem_append_iff _ (qOrd.take k) x).mp hx with
      | inl hFP =>
        cases (mem_append_iff DK.sig.allFluents (roPrivateBasic DK M.desc) x).mp hFP with
        | inl hF0 =>
          have hnf := ((mem_filter_iff _ _ x).mp hxQ).2
          rw [(containsNat_iff DK.sig.allFluents x).mpr hF0] at hnf
          exact Bool.noConfusion hnf
        | inr hP =>
          have hB := ((mem_filter_iff _ _ x).mp hP).1
          have hD := ((mem_filter_iff _ _ x).mp hxQ).1
          exact hRO.2.2.1.1 x hB hD
      | inr htk =>
        match (mem_take_iff k qOrd x).mp htk with
        | ⟨m', hm', hm'k, hxm'⟩ =>
          have hlt2 : m' < k + 1 + j :=
            Nat.lt_of_lt_of_le hm'k (Nat.le_trans (Nat.le_succ k) (Nat.le_add_right (k + 1) j))
          exact hND m' (k + 1 + j) hm' hlt hlt2 (Eq.trans hxm' hget.symm)
    have hqkNotDrop : qOrd[k] ∉ qOrd.drop (k + 1) := by
      intro hdrop
      have ⟨j, hj, hxj⟩ := (mem_iff_exists_getElem (qOrd.drop (k + 1)) qOrd[k]).mp hdrop
      have hlt : k + 1 + j < qOrd.length := by
        rw [List.length_drop] at hj
        exact Nat.add_comm j (k + 1) ▸ Nat.add_lt_of_lt_sub hj
      have hget : qOrd[k + 1 + j] = qOrd[k] := by
        rw [← hxj]; exact List.getElem_drop.symm
      exact hND k (k + 1 + j) hk hlt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) j)) hget.symm
    constructor
    · intro x hx
      rw [hUeq, evalDefinedFold_not_mem M.desc _ (qOrd.drop (k + 1)) x (hNotInDrop x hx)]
      have hne : x ≠ qOrd[k] := by
        intro heq
        rw [heq] at hx
        have hqkQ : qOrd[k] ∈ roPrivateDefined DK M.desc :=
          (hSameQ qOrd[k]).mp ((mem_iff_exists_getElem qOrd qOrd[k]).mpr ⟨k, hk, rfl⟩)
        cases (mem_append_iff _ (qOrd.take k) qOrd[k]).mp hx with
        | inl hFP =>
          cases (mem_append_iff DK.sig.allFluents (roPrivateBasic DK M.desc) qOrd[k]).mp hFP with
          | inl hF0 =>
            have hnf := ((mem_filter_iff _ _ qOrd[k]).mp hqkQ).2
            rw [(containsNat_iff DK.sig.allFluents qOrd[k]).mpr hF0] at hnf
            exact Bool.noConfusion hnf
          | inr hP =>
            exact hRO.2.2.1.1 qOrd[k] ((mem_filter_iff _ _ _).mp hP).1 ((mem_filter_iff _ _ _).mp hqkQ).1
        | inr htk => exact not_mem_take_of_noDup hND hk htk
      exact setVal_ne uk hne _
    · rw [hUeq, evalDefinedFold_not_mem M.desc _ (qOrd.drop (k + 1)) qOrd[k] hqkNotDrop, setVal_self]
  constructor
  · intro r hr hh
    match (mem_map_iff _ M.desc.staticLaws r).mp hr with
    | ⟨law, hlaw, hreq⟩ =>
      rw [← hreq] at hh
      match hStQ law hlaw with
      | ⟨l, hl, _⟩ => rw [hl] at hh; exact Head.noConfusion hh
  · intro f hfQ
    match (mem_iff_exists_getElem qOrd f).mp ((hSameQ f).mpr hfQ) with
    | ⟨k, hk, hfk⟩ =>
      subst f
      have ⟨hagK, huVal⟩ := hStep k hk
      let uk := evalDefinedFold M.desc u0 (qOrd.take k)
      have hLitEq : ∀ b : Bool,
          reductHasLit (staticRules M.desc) u ⟨qOrd[k], b⟩ =
          reductHasLit (staticRules M.desc) uk ⟨qOrd[k], b⟩ := by
        intro b
        have heqR : ∀ r, r ∈ staticRules M.desc → r.head = Head.lit ⟨qOrd[k], b⟩ →
            r.body.eval u = r.body.eval uk := by
          intro r hr hh
          match (mem_map_iff _ M.desc.staticLaws r).mp hr with
          | ⟨law, hlaw, hreq⟩ =>
            rw [← hreq] at hh ⊢
            apply Formula.eval_congr_on_fluents
            intro g hg
            apply hagK g
            cases hDep k hk law hlaw ⟨qOrd[k], b⟩ hh rfl g hg with
            | inl hF0 => exact (mem_append_iff _ _ g).mpr (Or.inl ((mem_append_iff _ _ g).mpr (Or.inl hF0)))
            | inr hPQ => cases hPQ with
              | inl hP => exact (mem_append_iff _ _ g).mpr (Or.inl ((mem_append_iff _ _ g).mpr (Or.inr hP)))
              | inr htk => exact (mem_append_iff _ _ g).mpr (Or.inr htk)
        cases hu : reductHasLit (staticRules M.desc) u ⟨qOrd[k], b⟩ with
        | true =>
          match (reductHasLit_eq_true_iff _ u _).mp hu with
          | ⟨r, hr, hh, hb⟩ =>
            exact ((reductHasLit_eq_true_iff _ uk _).mpr ⟨r, hr, hh, by rw [← heqR r hr hh]; exact hb⟩).symm
        | false =>
          have hf1 := (reductHasLit_eq_false_iff _ u _).mp hu
          exact ((reductHasLit_eq_false_iff _ uk _).mpr fun r hr hh => by
            rw [← heqR r hr hh]; exact hf1 r hr hh).symm
      have hne := hCard k hk uk
      cases hpt : reductHasLit (staticRules M.desc) uk ⟨qOrd[k], true⟩ with
      | true =>
        have hnf : reductHasLit (staticRules M.desc) uk ⟨qOrd[k], false⟩ = false := by
          cases h2 : reductHasLit (staticRules M.desc) uk ⟨qOrd[k], false⟩ with
          | false => rfl
          | true => rw [hpt, h2] at hne; exact False.elim (hne rfl)
        have huT : u qOrd[k] = true := Eq.trans huVal hpt
        change (∃ r, r ∈ staticRules M.desc ∧ r.head = Head.lit ⟨qOrd[k], u qOrd[k]⟩ ∧ r.body.eval u = true) ∧
               (∀ r, r ∈ staticRules M.desc → r.head = Head.lit ⟨qOrd[k], !(u qOrd[k])⟩ → r.body.eval u = false)
        rw [huT]
        exact ⟨(reductHasLit_eq_true_iff _ u _).mp (Eq.trans (hLitEq true) hpt),
               (reductHasLit_eq_false_iff _ u _).mp (Eq.trans (hLitEq false) hnf)⟩
      | false =>
        have hnt : reductHasLit (staticRules M.desc) uk ⟨qOrd[k], false⟩ = true := by
          cases h2 : reductHasLit (staticRules M.desc) uk ⟨qOrd[k], false⟩ with
          | true => rfl
          | false => rw [hpt, h2] at hne; exact False.elim (hne rfl)
        have huF : u qOrd[k] = false := Eq.trans huVal hpt
        change (∃ r, r ∈ staticRules M.desc ∧ r.head = Head.lit ⟨qOrd[k], u qOrd[k]⟩ ∧ r.body.eval u = true) ∧
               (∀ r, r ∈ staticRules M.desc → r.head = Head.lit ⟨qOrd[k], !(u qOrd[k])⟩ → r.body.eval u = false)
        rw [huF]
        exact ⟨(reductHasLit_eq_true_iff _ u _).mp (Eq.trans (hLitEq false) hnt),
               (reductHasLit_eq_false_iff _ u _).mp (Eq.trans (hLitEq true) hpt)⟩

/-- **T4 (Theorem 2(i) Admissibility):** For any read-only extension `m` over `K`, admissible
    base state `s`, and complete private basic assignment `Y` on `P`, `ext_M(s, Y)` is causally
    admissible under `K ∪ {m}`. -/
theorem thm2_part1_extM_admissible (R : RATSystem) (K : List ModId) (m : ModId)
    (qOrd : List Fluent) (hRO : IsReadOnlyExt R K m qOrd) (s : Valuation)
    (hAdmS : isAdmissibleDesc (activeDesc R K) s) (Y : List Lit)
    (hY : CompleteLitList (roPrivateBasic (activeDesc R K) (R.modOf m).desc) Y) :
    isAdmissibleDesc (activeDesc R (K ++ [m])) (extM (R.modOf m).desc qOrd s Y) := by
  let DK := activeDesc R K
  let M := R.modOf m
  let u := extM M.desc qOrd s Y
  let F0 := DK.sig.allFluents
  let P := roPrivateBasic DK M.desc
  let Q := roPrivateDefined DK M.desc
  have hWFK : WellFormedDesc DK := hRO.2.1
  have hWFM : WellFormedDesc M.desc := hRO.2.2.1
  have hStQ := hRO.2.2.2.2.2.2.1
  have hagF0 : AgreeOn F0 u s := extM_agrees_F0 R K m qOrd hRO s Y hY
  have hCE_K_u : IsCE F0 (stateTheoryDesc DK u) u := by
    have hSameF : basicFactRules DK.sig.basicFluents u = basicFactRules DK.sig.basicFluents s := by
      unfold basicFactRules
      suffices ∀ bs : List Fluent, (∀ f, f ∈ bs → f ∈ F0) →
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, u f⟩) Formula.top) =
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, s f⟩) Formula.top) by
        exact this DK.sig.basicFluents (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf))
      intro bs hsub
      induction bs with
      | nil => rfl
      | cons hd tl ih =>
        show CausalRule.mk (Head.lit ⟨hd, u hd⟩) Formula.top :: _ =
             CausalRule.mk (Head.lit ⟨hd, s hd⟩) Formula.top :: _
        rw [hagF0 hd (hsub hd (List.Mem.head tl)), ih (fun f hf => hsub f (List.Mem.tail hd hf))]
    unfold stateTheoryDesc
    rw [hSameF]
    have hBodK : TheoryBodiesIn F0 (stateTheoryDesc DK s) :=
      theoryBodies_append
        (basicFactRules_heads_bodies DK.sig.basicFluents F0
          (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) s).2
        (wf_heads_in_all DK hWFK).2
    exact (IsCE_congr_val hBodK (agreeOn_symm hagF0)).mp hAdmS.2
  have hCE_P_u : IsCE P (basicFactRules P u) u := by
    refine ⟨?_, ?_⟩
    · intro r hr hh
      match (mem_map_iff _ P r).mp hr with
      | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
    · intro f hfP
      refine ⟨⟨⟨Head.lit ⟨f, u f⟩, Formula.top⟩, (mem_map_iff _ P _).mpr ⟨f, hfP, rfl⟩, rfl, rfl⟩, ?_⟩
      intro r hr hh
      match (mem_map_iff _ P r).mp hr with
      | ⟨g, _, hreq⟩ =>
        rw [← hreq] at hh
        have hl := Head.lit.inj hh
        have hgf : g = f := congrArg Lit.fluent hl
        have hpos : u g = !(u f) := congrArg Lit.pos hl
        rw [hgf] at hpos
        cases huf : u f with
        | true => rw [huf] at hpos; exact Bool.noConfusion hpos
        | false => rw [huf] at hpos; exact Bool.noConfusion hpos
  have hCE_Q_u : IsCE Q (staticRules M.desc) u := extM_isCE_Q R K m qOrd hRO s Y hY
  have hDisjPQ : ∀ f, f ∈ P → f ∉ Q := fun f hP hQ =>
    hWFM.1 f ((mem_filter_iff _ _ f).mp hP).1 ((mem_filter_iff _ _ f).mp hQ).1
  have hDisjF0_PQ : ∀ f, f ∈ F0 → f ∉ P ++ Q := by
    intro f hf0 hPQ
    cases (mem_append_iff P Q f).mp hPQ with
    | inl hP =>
      have hnf := ((mem_filter_iff _ _ f).mp hP).2
      rw [(containsNat_iff F0 f).mpr hf0] at hnf; exact Bool.noConfusion hnf
    | inr hQ =>
      have hnf := ((mem_filter_iff _ _ f).mp hQ).2
      rw [(containsNat_iff F0 f).mpr hf0] at hnf; exact Bool.noConfusion hnf
  have hCE_PQ_u : IsCE (P ++ Q) (basicFactRules P u ++ staticRules M.desc) u := by
    apply (IsCE_append_disjoint hDisjPQ
      (basicFactRules_heads_bodies P P (fun _ h => h) u).1
      (fun r hr l hh => by
        match (mem_map_iff _ M.desc.staticLaws r).mp hr with
        | ⟨law, hlaw, hreq⟩ =>
          rw [← hreq] at hh
          match hStQ law hlaw with
          | ⟨l', hl', hlQ⟩ =>
            have heq : l' = l := Head.lit.inj (Eq.trans hl'.symm hh)
            exact heq ▸ hlQ)).mpr
    exact ⟨hCE_P_u, hCE_Q_u⟩
  have hCE_all : IsCE (F0 ++ (P ++ Q))
      (stateTheoryDesc DK u ++ (basicFactRules P u ++ staticRules M.desc)) u := by
    apply (IsCE_append_disjoint hDisjF0_PQ
      (theoryHeads_append
        (basicFactRules_heads_bodies DK.sig.basicFluents F0
          (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) u).1
        (wf_heads_in_all DK hWFK).1)
      (theoryHeads_append
        (basicFactRules_heads_bodies P (P ++ Q) (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) u).1
        (fun r hr l hh => by
          match (mem_map_iff _ M.desc.staticLaws r).mp hr with
          | ⟨law, hlaw, hreq⟩ =>
            rw [← hreq] at hh
            match hStQ law hlaw with
            | ⟨l', hl', hlQ⟩ =>
              have heq : l' = l := Head.lit.inj (Eq.trans hl'.symm hh)
              exact (mem_append_iff P Q l.fluent).mpr (Or.inr (heq ▸ hlQ))))).mpr
    exact ⟨hCE_K_u, hCE_PQ_u⟩
  have hDomEq : SameElems (unionDesc DK M.desc).sig.allFluents (F0 ++ (P ++ Q)) := by
    intro f
    rw [unionDesc_allFluents_sameElems DK M.desc f, mem_append_iff, mem_append_iff, mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl hf0 => exact Or.inl hf0
      | inr hfM =>
        cases hc : containsNat F0 f with
        | true => exact Or.inl ((containsNat_iff F0 f).mp hc)
        | false =>
          cases (mem_append_iff M.desc.sig.basicFluents M.desc.sig.definedFluents f).mp hfM with
          | inl hbM => exact Or.inr (Or.inl ((mem_filter_iff _ _ f).mpr ⟨hbM, by rw [hc]; rfl⟩))
          | inr hdM => exact Or.inr (Or.inr ((mem_filter_iff _ _ f).mpr ⟨hdM, by rw [hc]; rfl⟩))
    · intro h
      cases h with
      | inl hf0 => exact Or.inl hf0
      | inr hPQ => cases hPQ with
        | inl hP => exact Or.inr ((mem_append_iff _ _ f).mpr (Or.inl ((mem_filter_iff _ _ f).mp hP).1))
        | inr hQ => exact Or.inr ((mem_append_iff _ _ f).mpr (Or.inr ((mem_filter_iff _ _ f).mp hQ).1))
  have hRulesEq : SameElems (stateTheoryDesc (unionDesc DK M.desc) u)
      (stateTheoryDesc DK u ++ (basicFactRules P u ++ staticRules M.desc)) := by
    intro r
    unfold stateTheoryDesc unionDesc unionSig basicFactRules staticRules
    rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
    rw [mem_map_iff, mem_map_iff, mem_map_iff, mem_map_iff, mem_map_iff, mem_map_iff]
    constructor
    · intro h
      cases h with
      | inl h1 => match h1 with
        | ⟨f, hf, hreq⟩ =>
          cases (mem_append_iff DK.sig.basicFluents M.desc.sig.basicFluents f).mp hf with
          | inl hfK => exact Or.inl (Or.inl ⟨f, hfK, hreq⟩)
          | inr hfM =>
            cases hc : containsNat F0 f with
            | true =>
              have hf0 := (containsNat_iff F0 f).mp hc
              have hfBK : f ∈ DK.sig.basicFluents := by
                cases (mem_append_iff DK.sig.basicFluents DK.sig.definedFluents f).mp hf0 with
                | inl hb => exact hb
                | inr hd =>
                  have hCompat := hRO.2.2.2.1
                  unfold Signature.compatible at hCompat
                  have hdisj := (listsDisjoint_iff _ _).mp (bool_and_right hCompat)
                  exact False.elim (hdisj f hfM hd)
              exact Or.inl (Or.inl ⟨f, hfBK, hreq⟩)
            | false =>
              exact Or.inr (Or.inl ⟨f, (mem_filter_iff _ _ f).mpr ⟨hfM, by rw [hc]; rfl⟩, hreq⟩)
      | inr h1 => match h1 with
        | ⟨law, hl, hreq⟩ =>
          cases (mem_append_iff DK.staticLaws M.desc.staticLaws law).mp hl with
          | inl hlK => exact Or.inl (Or.inr ⟨law, hlK, hreq⟩)
          | inr hlM => exact Or.inr (Or.inr ⟨law, hlM, hreq⟩)
    · intro h
      cases h with
      | inl hK => cases hK with
        | inl h1 => match h1 with | ⟨f, hfK, hreq⟩ => exact Or.inl ⟨f, (mem_append_iff _ _ f).mpr (Or.inl hfK), hreq⟩
        | inr h1 => match h1 with | ⟨law, hlK, hreq⟩ => exact Or.inr ⟨law, (mem_append_iff _ _ law).mpr (Or.inl hlK), hreq⟩
      | inr hM => cases hM with
        | inl h1 => match h1 with
          | ⟨f, hfP, hreq⟩ =>
            exact Or.inl ⟨f, (mem_append_iff _ _ f).mpr (Or.inr ((mem_filter_iff _ _ f).mp hfP).1), hreq⟩
        | inr h1 => match h1 with
          | ⟨law, hlM, hreq⟩ => exact Or.inr ⟨law, (mem_append_iff _ _ law).mpr (Or.inr hlM), hreq⟩
  refine ⟨agreeOn_refl _ _, ?_⟩
  rw [activeDesc_append_singleton]
  exact (IsCE_congr_rules hDomEq hRulesEq).mpr hCE_all

/-- **T4 (Theorem 2(i) Action Projection Preservation):** For a read-only extension `m` over `K`,
    starting from `u = ext_M(s, Y)`, every non-reconfiguring action `a ∈ A0` preserves exact
    `F0` successor projections (`{w ∩ Lit(F0) | w ∈ Succ_{K∪{m}}(u, a)} = Succ_K(s, a)`). -/
theorem thm2_part1_readonly_action_projection (R : RATSystem) (K : List ModId) (m : ModId)
    (qOrd : List Fluent) (hRO : IsReadOnlyExt R K m qOrd) (s : Valuation)
    (hAdmS : isAdmissibleDesc (activeDesc R K) s) (Y : List Lit)
    (hY : CompleteLitList (roPrivateBasic (activeDesc R K) (R.modOf m).desc) Y)
    (aid : ActionId) (hActK : Action.ord aid ∈ (activeDesc R K).sig.actions) :
    ProjectionPreservedSpec (activeDesc R K).sig.allFluents
      (fun w => ratStep R ⟨K ++ [m], extM (R.modOf m).desc qOrd s Y⟩ (Action.ord aid) ⟨K ++ [m], w⟩)
      (fun v => ratStep R ⟨K, s⟩ (Action.ord aid) ⟨K, v⟩) := by
  let DK := activeDesc R K
  let M := R.modOf m
  let F0 := DK.sig.allFluents
  let P := roPrivateBasic DK M.desc
  let Q := roPrivateDefined DK M.desc
  let a := Action.ord aid
  let u := extM M.desc qOrd s Y
  have hWFK : WellFormedDesc DK := hRO.2.1
  have hWFM : WellFormedDesc M.desc := hRO.2.2.1
  have hCompat : Signature.compatible DK.sig M.desc.sig = true := hRO.2.2.2.1
  have hStQ := hRO.2.2.2.2.2.2.1
  have hDynP := hRO.2.2.2.2.2.2.2.2.2.1
  have hDynTop := hRO.2.2.2.2.2.2.2.2.2.2.1
  have hDynCons := hRO.2.2.2.2.2.2.2.2.2.2.2.1
  have hNoBlk := hRO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hagUS : AgreeOn F0 u s := extM_agrees_F0 R K m qOrd hRO s Y hY
  have hAdmU : isAdmissibleDesc (activeDesc R (K ++ [m])) u :=
    thm2_part1_extM_admissible R K m qOrd hRO s hAdmS Y hY
  have hWFU : WellFormedDesc (unionDesc DK M.desc) := by
    refine ⟨unionDesc_basic_disjoint_defined DK M.desc hWFK hWFM hCompat, ?_, ?_, ?_⟩
    · intro r hr
      cases (mem_append_iff DK.staticLaws M.desc.staticLaws r).mp hr with
      | inl hrK =>
        exact ⟨fun l hl => (union_allFluents_sameElems DK.sig M.desc.sig l.fluent).mpr
                ((mem_append_iff _ _ _).mpr (Or.inl ((hWFK.2.1 r hrK).1 l hl))),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                ((mem_append_iff _ _ _).mpr (Or.inl ((hWFK.2.1 r hrK).2 f hf)))⟩
      | inr hrM =>
        exact ⟨fun l hl => (union_allFluents_sameElems DK.sig M.desc.sig l.fluent).mpr
                ((mem_append_iff _ _ _).mpr (Or.inr ((hWFM.2.1 r hrM).1 l hl))),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                ((mem_append_iff _ _ _).mpr (Or.inr ((hWFM.2.1 r hrM).2 f hf)))⟩
    · intro r hr
      cases (mem_append_iff DK.dynamicLaws M.desc.dynamicLaws r).mp hr with
      | inl hrK =>
        exact ⟨(mem_append_iff _ _ _).mpr (Or.inl (hWFK.2.2.1 r hrK).1),
               (mem_append_iff _ _ _).mpr (Or.inl (hWFK.2.2.1 r hrK).2.1),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inl ((hWFK.2.2.1 r hrK).2.2.1 f hf))),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inl ((hWFK.2.2.1 r hrK).2.2.2 f hf)))⟩
      | inr hrM =>
        exact ⟨(mem_append_iff _ _ _).mpr (Or.inr (hWFM.2.2.1 r hrM).1),
               (mem_append_iff _ _ _).mpr (Or.inr (hWFM.2.2.1 r hrM).2.1),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inr ((hWFM.2.2.1 r hrM).2.2.1 f hf))),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inr ((hWFM.2.2.1 r hrM).2.2.2 f hf)))⟩
    · intro r hr
      cases (mem_append_iff DK.nonExecLaws M.desc.nonExecLaws r).mp hr with
      | inl hrK =>
        exact ⟨(mem_append_iff _ _ _).mpr (Or.inl (hWFK.2.2.2 r hrK).1),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inl ((hWFK.2.2.2 r hrK).2 f hf)))⟩
      | inr hrM =>
        exact ⟨(mem_append_iff _ _ _).mpr (Or.inr (hWFM.2.2.2 r hrM).1),
               fun f hf => (union_allFluents_sameElems DK.sig M.desc.sig f).mpr
                 ((mem_append_iff _ _ _).mpr (Or.inr ((hWFM.2.2.2 r hrM).2 f hf)))⟩
  have hEnaEq : isEnabledDesc (unionDesc DK M.desc) a u = isEnabledDesc DK a s := by
    have hInU : containsAct (unionDesc DK M.desc).sig.actions a = true :=
      (containsAct_iff _ a).mpr ((mem_append_iff _ _ a).mpr (Or.inl hActK))
    have hInK : containsAct DK.sig.actions a = true := (containsAct_iff _ a).mpr hActK
    have hBlkEq : isBlockedDesc (unionDesc DK M.desc) a u = isBlockedDesc DK a s := by
      cases hb : isBlockedDesc DK a s with
      | true =>
        match (any_eq_true_iff _ DK.nonExecLaws).mp hb with
        | ⟨r, hrK, hrc⟩ =>
          have hact : r.act = a := of_decide_eq_true (bool_and_left hrc)
          have hevU : r.cond.eval u = true := by
            rw [Formula.eval_congr_on_fluents r.cond u s (fun f hf => hagUS f ((hWFK.2.2.2 r hrK).2 f hf))]
            exact bool_and_right hrc
          exact (any_eq_true_iff _ (unionDesc DK M.desc).nonExecLaws).mpr
            ⟨r, (mem_append_iff _ _ r).mpr (Or.inl hrK), by rw [decide_eq_true hact, hevU]; rfl⟩
      | false =>
        apply (any_eq_false_iff _ (unionDesc DK M.desc).nonExecLaws).mpr
        intro r hr
        cases (mem_append_iff DK.nonExecLaws M.desc.nonExecLaws r).mp hr with
        | inl hrK =>
          have hfs := (any_eq_false_iff _ DK.nonExecLaws).mp hb r hrK
          rw [Formula.eval_congr_on_fluents r.cond u s (fun f hf => hagUS f ((hWFK.2.2.2 r hrK).2 f hf))]
          exact hfs
        | inr hrM =>
          have hne : decide (r.act = a) = false :=
            bool_eq_false_of_not_true (fun hd => hNoBlk r hrM aid (of_decide_eq_true hd) hActK)
          rw [hne]; rfl
    unfold isEnabledDesc
    rw [hInU, hInK, hBlkEq]
  -- Define private basic inertia + M dynamic rules
  let pInertia : CausalTheory := P.map (fun f => ⟨Head.lit ⟨f, u f⟩, Formula.ofLit ⟨f, u f⟩⟩)
  let tPQ : CausalTheory := (ordDynamicRules M.desc u a ++ pInertia) ++ staticRules M.desc
  have hDisjPQ : ∀ f, f ∈ P → f ∉ Q := fun f hP hQ =>
    hWFM.1 f ((mem_filter_iff _ _ f).mp hP).1 ((mem_filter_iff _ _ f).mp hQ).1
  have hDisjF0_PQ : ∀ f, f ∈ F0 → f ∉ P ++ Q := by
    intro f hf0 hPQ
    cases (mem_append_iff P Q f).mp hPQ with
    | inl hP =>
      have hnf := ((mem_filter_iff _ _ f).mp hP).2
      rw [(containsNat_iff F0 f).mpr hf0] at hnf; exact Bool.noConfusion hnf
    | inr hQ =>
      have hnf := ((mem_filter_iff _ _ f).mp hQ).2
      rw [(containsNat_iff F0 f).mpr hf0] at hnf; exact Bool.noConfusion hnf
  have hDomEq : SameElems (unionDesc DK M.desc).sig.allFluents (F0 ++ (P ++ Q)) := by
    intro f
    rw [unionDesc_allFluents_sameElems DK M.desc f, mem_append_iff, mem_append_iff, mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl hf0 => exact Or.inl hf0
      | inr hfM =>
        cases hc : containsNat F0 f with
        | true => exact Or.inl ((containsNat_iff F0 f).mp hc)
        | false =>
          cases (mem_append_iff M.desc.sig.basicFluents M.desc.sig.definedFluents f).mp hfM with
          | inl hbM => exact Or.inr (Or.inl ((mem_filter_iff _ _ f).mpr ⟨hbM, by rw [hc]; rfl⟩))
          | inr hdM => exact Or.inr (Or.inr ((mem_filter_iff _ _ f).mpr ⟨hdM, by rw [hc]; rfl⟩))
    · intro h
      cases h with
      | inl hf0 => exact Or.inl hf0
      | inr hPQ => cases hPQ with
        | inl hP => exact Or.inr ((mem_append_iff _ _ f).mpr (Or.inl ((mem_filter_iff _ _ f).mp hP).1))
        | inr hQ => exact Or.inr ((mem_append_iff _ _ f).mpr (Or.inr ((mem_filter_iff _ _ f).mp hQ).1))
  have hDynKeq : ordDynamicRules DK u a = ordDynamicRules DK s a := by
    unfold ordDynamicRules
    suffices ∀ laws : List DynamicLaw,
        (∀ r, r ∈ laws → ∀ f, f ∈ r.afterCond.fluents → f ∈ F0) →
        laws.filter (fun r => decide (r.act = a) && r.afterCond.eval u) =
        laws.filter (fun r => decide (r.act = a) && r.afterCond.eval s) by
      rw [this DK.dynamicLaws (fun r hr => (hWFK.2.2.1 r hr).2.2.2)]
    intro laws hsub
    induction laws with
    | nil => rfl
    | cons hd tl ih =>
      have hev : hd.afterCond.eval u = hd.afterCond.eval s :=
        Formula.eval_congr_on_fluents hd.afterCond u s (fun f hf => hagUS f (hsub hd (List.Mem.head tl) f hf))
      unfold List.filter; rw [hev]
      cases (decide (hd.act = a) && hd.afterCond.eval s) with
      | true => exact congrArg (List.cons hd) (ih (fun r hr => hsub r (List.Mem.tail hd hr)))
      | false => exact ih (fun r hr => hsub r (List.Mem.tail hd hr))
  have hInKeq : ordInertiaRules DK u = ordInertiaRules DK s := by
    unfold ordInertiaRules
    suffices ∀ bs : List Fluent, (∀ f, f ∈ bs → f ∈ F0) →
        bs.map (fun f => CausalRule.mk (Head.lit ⟨f, u f⟩) (Formula.ofLit ⟨f, u f⟩)) =
        bs.map (fun f => CausalRule.mk (Head.lit ⟨f, s f⟩) (Formula.ofLit ⟨f, s f⟩)) by
      exact this DK.sig.basicFluents (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf))
    intro bs hsub
    induction bs with
    | nil => rfl
    | cons hd tl ih =>
      show CausalRule.mk (Head.lit ⟨hd, u hd⟩) (Formula.ofLit ⟨hd, u hd⟩) :: _ =
           CausalRule.mk (Head.lit ⟨hd, s hd⟩) (Formula.ofLit ⟨hd, s hd⟩) :: _
      rw [hagUS hd (hsub hd (List.Mem.head tl)), ih (fun f hf => hsub f (List.Mem.tail hd hf))]
  have hStepRulesEq : SameElems (ordStepTheory (unionDesc DK M.desc) u a) (ordStepTheory DK s a ++ tPQ) := by
    intro r
    unfold ordStepTheory tPQ
    have hstU : staticRules (unionDesc DK M.desc) = staticRules DK ++ staticRules M.desc := by
      unfold staticRules unionDesc; exact List.map_append
    have hdyU : ordDynamicRules (unionDesc DK M.desc) u a = ordDynamicRules DK s a ++ ordDynamicRules M.desc u a := by
      unfold ordDynamicRules unionDesc; rw [filter_append, List.map_append]
      show ordDynamicRules DK u a ++ ordDynamicRules M.desc u a = _
      rw [hDynKeq]
      rfl
    have hinU : SameElems (ordInertiaRules (unionDesc DK M.desc) u) (ordInertiaRules DK s ++ pInertia) := by
      intro x
      rw [← hInKeq]
      unfold ordInertiaRules pInertia unionDesc unionSig
      rw [List.map_append, mem_append_iff, mem_append_iff]
      rw [mem_map_iff, mem_map_iff, mem_map_iff]
      constructor
      · intro h
        cases h with
        | inl h1 => exact Or.inl h1
        | inr h1 => match h1 with
          | ⟨f, hfM, hreq⟩ =>
            cases hc : containsNat F0 f with
            | true =>
              have hf0 := (containsNat_iff F0 f).mp hc
              have hfBK : f ∈ DK.sig.basicFluents := by
                cases (mem_append_iff DK.sig.basicFluents DK.sig.definedFluents f).mp hf0 with
                | inl hb => exact hb
                | inr hd =>
                  have hC := hCompat
                  unfold Signature.compatible at hC
                  exact False.elim (((listsDisjoint_iff _ _).mp (bool_and_right hC)) f hfM hd)
              exact Or.inl ⟨f, hfBK, hreq⟩
            | false => exact Or.inr ⟨f, (mem_filter_iff _ _ f).mpr ⟨hfM, by rw [hc]; rfl⟩, hreq⟩
      · intro h
        cases h with
        | inl h1 => exact Or.inl h1
        | inr h1 => match h1 with | ⟨f, hfP, hreq⟩ => exact Or.inr ⟨f, ((mem_filter_iff _ _ f).mp hfP).1, hreq⟩
    rw [hstU, hdyU, mem_append_iff, mem_append_iff, hinU r]
    rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff,
        mem_append_iff, mem_append_iff, mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl h1 => cases h1 with
        | inl h2 => cases h2 with
          | inl hsK => exact Or.inl (Or.inl (Or.inl hsK))
          | inr hsM => exact Or.inr (Or.inr hsM)
        | inr h2 => cases h2 with
          | inl hdK => exact Or.inl (Or.inl (Or.inr hdK))
          | inr hdM => exact Or.inr (Or.inl (Or.inl hdM))
      | inr h1 => cases h1 with
        | inl hiK => exact Or.inl (Or.inr hiK)
        | inr hiP => exact Or.inr (Or.inl (Or.inr hiP))
    · intro h
      cases h with
      | inl h1 => cases h1 with
        | inl h2 => cases h2 with
          | inl hsK => exact Or.inl (Or.inl (Or.inl hsK))
          | inr hdK => exact Or.inl (Or.inr (Or.inl hdK))
        | inr hiK => exact Or.inr (Or.inl hiK)
      | inr h1 => cases h1 with
        | inl h2 => cases h2 with
          | inl hdM => exact Or.inl (Or.inr (Or.inr hdM))
          | inr hiP => exact Or.inr (Or.inr hiP)
        | inr hsM => exact Or.inl (Or.inl (Or.inr hsM))
  have hHeadsP : TheoryHeadsIn P (ordDynamicRules M.desc u a ++ pInertia) := by
    apply theoryHeads_append
    · intro r hr l hh
      match (mem_map_iff _ _ r).mp hr with
      | ⟨law, hlf, hreq⟩ =>
        rw [← hreq] at hh
        have hle : law.head = l := Head.lit.inj hh
        rw [← hle]
        exact hDynP law ((mem_filter_iff _ _ law).mp hlf).1
    · intro r hr l hh
      match (mem_map_iff _ P r).mp hr with
      | ⟨g, hgP, hreq⟩ =>
        rw [← hreq] at hh
        exact (congrArg Lit.fluent (Head.lit.inj hh)) ▸ hgP
  have hHeadsQ : TheoryHeadsIn Q (staticRules M.desc) := by
    intro r hr l hh
    match (mem_map_iff _ M.desc.staticLaws r).mp hr with
    | ⟨law, hlaw, hreq⟩ =>
      rw [← hreq] at hh
      match hStQ law hlaw with
      | ⟨l', hl', hlQ⟩ => exact (Head.lit.inj (Eq.trans hl'.symm hh)) ▸ hlQ
  have hHeadsPQ : TheoryHeadsIn (P ++ Q) tPQ := by
    apply theoryHeads_append
    · intro r hr l hh; exact (mem_append_iff P Q l.fluent).mpr (Or.inl (hHeadsP r hr l hh))
    · intro r hr l hh; exact (mem_append_iff P Q l.fluent).mpr (Or.inr (hHeadsQ r hr l hh))
  have hHeadsKStep : TheoryHeadsIn F0 (ordStepTheory DK s a) :=
    theoryHeads_append
      (theoryHeads_append (wf_heads_in_all DK hWFK).1 (ordDynamicRules_heads_bodies DK hWFK s a).1)
      (ordInertiaRules_heads_bodies DK s).1
  have hStepDecomp : ∀ w : Valuation,
      IsCE (unionDesc DK M.desc).sig.allFluents (ordStepTheory (unionDesc DK M.desc) u a) w ↔
      IsCE F0 (ordStepTheory DK s a) w ∧
      IsCE P (ordDynamicRules M.desc u a ++ pInertia) w ∧
      IsCE Q (staticRules M.desc) w := by
    intro w
    rw [IsCE_congr_rules hDomEq hStepRulesEq]
    rw [IsCE_append_disjoint hDisjF0_PQ hHeadsKStep hHeadsPQ]
    change IsCE F0 (ordStepTheory DK s a) w ∧
      IsCE (P ++ Q) ((ordDynamicRules M.desc u a ++ pInertia) ++ staticRules M.desc) w ↔ _
    rw [IsCE_append_disjoint hDisjPQ hHeadsP hHeadsQ]
  have hBodK : TheoryBodiesIn F0 (ordStepTheory DK s a) :=
    theoryBodies_append
      (theoryBodies_append (wf_heads_in_all DK hWFK).2 (ordDynamicRules_heads_bodies DK hWFK s a).2)
      (ordInertiaRules_heads_bodies DK s).2
  -- Construct next private basic assignment Y' (Section 5.4 proof sketch)
  let nextPBit (p : Fluent) : Bool :=
    if reductHasLit (ordDynamicRules M.desc u a) u ⟨p, true⟩ then true
    else if reductHasLit (ordDynamicRules M.desc u a) u ⟨p, false⟩ then false
    else u p
  let Y' : List Lit := P.map (fun p => ⟨p, nextPBit p⟩)
  have hY'Comp : CompleteLitList P Y' := by
    refine ⟨?_, ?_⟩
    · intro l hl
      match (mem_map_iff _ P l).mp hl with
      | ⟨p, hpP, hlp⟩ => rw [← hlp]; exact hpP
    · intro p hpP
      cases hpb : nextPBit p with
      | true =>
        refine Or.inl ⟨(mem_map_iff _ P _).mpr ⟨p, hpP, by rw [hpb]⟩, ?_⟩
        intro hmem
        match (mem_map_iff _ P _).mp hmem with
        | ⟨q, _, hqeq⟩ =>
          have hqp : q = p := congrArg Lit.fluent hqeq
          have hneg : nextPBit q = false := congrArg Lit.pos hqeq
          rw [hqp, hpb] at hneg; exact Bool.noConfusion hneg
      | false =>
        refine Or.inr ⟨(mem_map_iff _ P _).mpr ⟨p, hpP, by rw [hpb]⟩, ?_⟩
        intro hmem
        match (mem_map_iff _ P _).mp hmem with
        | ⟨q, _, hqeq⟩ =>
          have hqp : q = p := congrArg Lit.fluent hqeq
          have hpos : nextPBit q = true := congrArg Lit.pos hqeq
          rw [hqp, hpb] at hpos; exact Bool.noConfusion hpos
  have hY'Val : ∀ p, p ∈ P → valOfLits Y' p = nextPBit p := by
    intro p hpP
    exact (valOfLits_mem_iff hY'Comp hpP (nextPBit p)).mp
      ((mem_map_iff _ P _).mpr ⟨p, hpP, rfl⟩)
  intro v
  constructor
  · intro ⟨w, hstU, hag⟩
    have hOrdU := ((prop1_fixed_module_equiv R (K ++ [m]) (K ++ [m])
      (by rw [activeDesc_append_singleton]; exact hWFU) u w aid).mp hstU).2
    rw [activeDesc_append_singleton] at hOrdU
    have hEnaK : isEnabledDesc DK a s = true := by rw [← hEnaEq]; exact hOrdU.2.2.1
    have hCEK_v : IsCE F0 (ordStepTheory DK s a) v :=
      (IsCE_congr_val hBodK hag).mp ((hStepDecomp w).mp hOrdU.2.2.2).1
    have hAdmV : isAdmissibleDesc DK v := by
      have hSingle : IsCE F0 (singleStepTheory R K s a K []) v := by
        rw [singleStepTheory_self_eq_ord R K hWFK s a]; exact hCEK_v
      exact admissible_of_singleStep_IsCE R K K s v a [] hWFK.1 (fun _ hx => by cases hx) hSingle
    exact (prop1_fixed_module_equiv R K K hWFK s v aid).mpr ⟨rfl, hAdmS, hAdmV, hEnaK, hCEK_v⟩
  · intro hstK
    have hOrdK := ((prop1_fixed_module_equiv R K K hWFK s v aid).mp hstK).2
    let w := extM M.desc qOrd v Y'
    have hagK : AgreeOn F0 w v := extM_agrees_F0 R K m qOrd hRO v Y' hY'Comp
    have hagP : ∀ p, p ∈ P → w p = nextPBit p := fun p hpP =>
      Eq.trans (extM_agrees_P R K m qOrd hRO v Y' hY'Comp p hpP) (hY'Val p hpP)
    have hDynTopEval : ∀ r, r ∈ ordDynamicRules M.desc u a → r.body = Formula.top := by
      intro r hr
      match (mem_map_iff _ _ r).mp hr with
      | ⟨law, hlf, hreq⟩ =>
        have ⟨hlawM, hfilt⟩ := (mem_filter_iff _ M.desc.dynamicLaws law).mp hlf
        have hact : law.act = a := of_decide_eq_true (bool_and_left hfilt)
        rw [← hreq]
        exact hDynTop law hlawM (hact.symm ▸ hActK) (by rw [hact]; rfl)
    have hCE_P_w : IsCE P (ordDynamicRules M.desc u a ++ pInertia) w := by
      constructor
      · intro r hr hh
        cases (mem_append_iff _ pInertia r).mp hr with
        | inl hd =>
          match (mem_map_iff _ _ r).mp hd with
          | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
        | inr hi =>
          match (mem_map_iff _ P r).mp hi with
          | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
      · intro p hpP
        have hwp : w p = nextPBit p := hagP p hpP
        have hNoClash := hDynCons a hActK rfl u p hpP
        cases ht : reductHasLit (ordDynamicRules M.desc u a) u ⟨p, true⟩ with
        | true =>
          have hwf : reductHasLit (ordDynamicRules M.desc u a) u ⟨p, false⟩ = false :=
            bool_eq_false_of_not_true (fun hf => hNoClash ⟨ht, hf⟩)
          have hwpT : w p = true := by rw [hwp]; unfold nextPBit; rw [ht]; rfl
          rw [hwpT]
          constructor
          · match (reductHasLit_eq_true_iff _ u _).mp ht with
            | ⟨r, hr, hh, _⟩ =>
              exact ⟨r, (mem_append_iff _ pInertia r).mpr (Or.inl hr), hh, by rw [hDynTopEval r hr]; rfl⟩
          · intro r hr hh
            cases (mem_append_iff _ pInertia r).mp hr with
            | inl hd =>
              have hfb := (reductHasLit_eq_false_iff _ u ⟨p, false⟩).mp hwf r hd hh
              rw [hDynTopEval r hd] at hfb ⊢; exact hfb
            | inr hi =>
              match (mem_map_iff _ P r).mp hi with
              | ⟨g, _, hreq⟩ =>
                rw [← hreq] at hh ⊢
                have hl := Head.lit.inj hh
                have hgp : g = p := congrArg Lit.fluent hl
                have huf : u g = false := congrArg Lit.pos hl
                subst g
                rw [Formula.eval_ofLit, hwpT, huf]; rfl
        | false =>
          cases hf : reductHasLit (ordDynamicRules M.desc u a) u ⟨p, false⟩ with
          | true =>
            have hwpF : w p = false := by rw [hwp]; unfold nextPBit; rw [ht, hf]; rfl
            rw [hwpF]
            constructor
            · match (reductHasLit_eq_true_iff _ u _).mp hf with
              | ⟨r, hr, hh, _⟩ =>
                exact ⟨r, (mem_append_iff _ pInertia r).mpr (Or.inl hr), hh, by rw [hDynTopEval r hr]; rfl⟩
            · intro r hr hh
              cases (mem_append_iff _ pInertia r).mp hr with
              | inl hd =>
                have hfb := (reductHasLit_eq_false_iff _ u ⟨p, true⟩).mp ht r hd hh
                rw [hDynTopEval r hd] at hfb ⊢; exact hfb
              | inr hi =>
                match (mem_map_iff _ P r).mp hi with
                | ⟨g, _, hreq⟩ =>
                  rw [← hreq] at hh ⊢
                  have hl := Head.lit.inj hh
                  have hgp : g = p := congrArg Lit.fluent hl
                  have hut : u g = true := congrArg Lit.pos hl
                  subst g
                  rw [Formula.eval_ofLit, hwpF, hut]; rfl
          | false =>
            have hwpU : w p = u p := by rw [hwp]; unfold nextPBit; rw [ht, hf]; rfl
            constructor
            · refine ⟨⟨Head.lit ⟨p, u p⟩, Formula.ofLit ⟨p, u p⟩⟩,
                (mem_append_iff _ pInertia _).mpr (Or.inr ((mem_map_iff _ P _).mpr ⟨p, hpP, rfl⟩)),
                by rw [hwpU], ?_⟩
              rw [Formula.eval_ofLit, hwpU]
              cases u p <;> rfl
            · intro r hr hh
              cases (mem_append_iff _ pInertia r).mp hr with
              | inl hd =>
                cases hup : u p with
                | true =>
                  rw [hwpU, hup] at hh
                  have hfb := (reductHasLit_eq_false_iff _ u ⟨p, false⟩).mp hf r hd hh
                  rw [hDynTopEval r hd] at hfb ⊢; exact hfb
                | false =>
                  rw [hwpU, hup] at hh
                  have hfb := (reductHasLit_eq_false_iff _ u ⟨p, true⟩).mp ht r hd hh
                  rw [hDynTopEval r hd] at hfb ⊢; exact hfb
              | inr hi =>
                match (mem_map_iff _ P r).mp hi with
                | ⟨g, _, hreq⟩ =>
                  rw [← hreq] at hh
                  have hl := Head.lit.inj hh
                  have hgp : g = p := congrArg Lit.fluent hl
                  have hne : u g = !(w p) := congrArg Lit.pos hl
                  rw [hgp, hwpU] at hne
                  cases hup : u p with
                  | true => rw [hup] at hne; exact Bool.noConfusion hne
                  | false => rw [hup] at hne; exact Bool.noConfusion hne
    have hCE_U_w : IsCE (unionDesc DK M.desc).sig.allFluents (ordStepTheory (unionDesc DK M.desc) u a) w :=
      (hStepDecomp w).mpr
        ⟨(IsCE_congr_val hBodK (agreeOn_symm hagK)).mp hOrdK.2.2.2,
         hCE_P_w,
         extM_isCE_Q R K m qOrd hRO v Y' hY'Comp⟩
    have hAdmW : isAdmissibleDesc (activeDesc R (K ++ [m])) w :=
      thm2_part1_extM_admissible R K m qOrd hRO v hOrdK.2.1 Y' hY'Comp
    have hEnaU : isEnabledDesc (unionDesc DK M.desc) a u = true := by rw [hEnaEq]; exact hOrdK.2.2.1
    refine ⟨w, (prop1_fixed_module_equiv R (K ++ [m]) (K ++ [m])
      (by rw [activeDesc_append_singleton]; exact hWFU) u w aid).mpr ⟨rfl, ?_⟩, hagK⟩
    rw [activeDesc_append_singleton] at hAdmU hAdmW ⊢
    exact ⟨hAdmU, hAdmW, hEnaU, hCE_U_w⟩

/-- **T4 (Theorem 2(ii) Loading Image Inclusion & Nonemptiness):** Loading a read-only extension `m`
    with no dynamic laws for `load(m)` in `L^d[K]` reaches every `ext_M(v, Y)` for `v ∈ Succ^0_K(s)`
    and `Y ∈ Init_M(s)` (inclusion into the `load(m)` successor set and guaranteed nonemptiness). -/
theorem thm2_part2_readonly_load_nonempty_image (R : RATSystem) (K : List ModId) (m : ModId)
    (qOrd : List Fluent) (hRO : IsReadOnlyExt R K m qOrd) (s : Valuation)
    (hAdmS : isAdmissibleDesc (activeDesc R K) s)
    (hEna : isEnabledRAT R K (Action.load m) s = true)
    (hNoDyn : ∀ r, r ∈ (activeDesc R K).dynamicLaws → r.act ≠ Action.load m) :
    (∀ v Y, InSucc0 R K s v → Y ∈ (R.modOf m).initFn s →
      ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], extM (R.modOf m).desc qOrd v Y⟩) ∧
    (∃ w, ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], w⟩) := by
  let DK := activeDesc R K
  let M := R.modOf m
  let F0 := DK.sig.allFluents
  let P := roPrivateBasic DK M.desc
  let Q := roPrivateDefined DK M.desc
  have hmNotK : m ∉ K := hRO.1
  have hWFK : WellFormedDesc DK := hRO.2.1
  have hWFM : WellFormedDesc M.desc := hRO.2.2.1
  have hCompat : Signature.compatible DK.sig M.desc.sig = true := hRO.2.2.2.1
  have hStQ := hRO.2.2.2.2.2.2.1
  have hInit := hRO.2.2.2.2.2.2.2.2.2.2.2.2.2 s hAdmS
  have hNextEq : nextModules K (Action.load m) = K ++ [m] := by
    unfold nextModules; dsimp only; rw [(containsNat_false_iff K m).mpr hmNotK]; rfl
  have hDisjPQ : ∀ f, f ∈ P → f ∉ Q := fun f hP hQ =>
    hWFM.1 f ((mem_filter_iff _ _ f).mp hP).1 ((mem_filter_iff _ _ f).mp hQ).1
  have hDisjF0_PQ : ∀ f, f ∈ F0 → f ∉ P ++ Q := by
    intro f hf0 hPQ
    cases (mem_append_iff P Q f).mp hPQ with
    | inl hP =>
      have hnf := ((mem_filter_iff _ _ f).mp hP).2
      rw [(containsNat_iff F0 f).mpr hf0] at hnf; exact Bool.noConfusion hnf
    | inr hQ =>
      have hnf := ((mem_filter_iff _ _ f).mp hQ).2
      rw [(containsNat_iff F0 f).mpr hf0] at hnf; exact Bool.noConfusion hnf
  have hDomEq : SameElems (unionDesc DK M.desc).sig.allFluents (F0 ++ (P ++ Q)) := by
    intro f
    rw [unionDesc_allFluents_sameElems DK M.desc f, mem_append_iff, mem_append_iff, mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl hf0 => exact Or.inl hf0
      | inr hfM =>
        cases hc : containsNat F0 f with
        | true => exact Or.inl ((containsNat_iff F0 f).mp hc)
        | false =>
          cases (mem_append_iff M.desc.sig.basicFluents M.desc.sig.definedFluents f).mp hfM with
          | inl hbM => exact Or.inr (Or.inl ((mem_filter_iff _ _ f).mpr ⟨hbM, by rw [hc]; rfl⟩))
          | inr hdM => exact Or.inr (Or.inr ((mem_filter_iff _ _ f).mpr ⟨hdM, by rw [hc]; rfl⟩))
    · intro h
      cases h with
      | inl hf0 => exact Or.inl hf0
      | inr hPQ => cases hPQ with
        | inl hP => exact Or.inr ((mem_append_iff _ _ f).mpr (Or.inl ((mem_filter_iff _ _ f).mp hP).1))
        | inr hQ => exact Or.inr ((mem_append_iff _ _ f).mpr (Or.inr ((mem_filter_iff _ _ f).mp hQ).1))
  have hMain : ∀ v Y, InSucc0 R K s v → Y ∈ M.initFn s →
      ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], extM M.desc qOrd v Y⟩ := by
    intro v Y hvSucc0 hYmem
    have hYcomp := hInit.2 Y hYmem
    let w := extM M.desc qOrd v Y
    have hagF0 : AgreeOn F0 w v := extM_agrees_F0 R K m qOrd hRO v Y hYcomp
    have hagP : AgreeOn P w (valOfLits Y) := extM_agrees_P R K m qOrd hRO v Y hYcomp
    have hBodK : TheoryBodiesIn F0 (succ0Theory DK s) :=
      theoryBodies_append (wf_heads_in_all DK hWFK).2 (ordInertiaRules_heads_bodies DK s).2
    have hCE_K_w : IsCE F0 (succ0Theory DK s) w := (IsCE_congr_val hBodK (agreeOn_symm hagF0)).mp hvSucc0
    have hCE_P_w : IsCE P (basicFactRules P (valOfLits Y)) w := by
      refine ⟨?_, ?_⟩
      · intro r hr hh
        match (mem_map_iff _ P r).mp hr with
        | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
      · intro p hpP
        have hwp : w p = valOfLits Y p := hagP p hpP
        refine ⟨⟨⟨Head.lit ⟨p, valOfLits Y p⟩, Formula.top⟩,
          (mem_map_iff _ P _).mpr ⟨p, hpP, rfl⟩, by rw [hwp], rfl⟩, ?_⟩
        intro r hr hh
        match (mem_map_iff _ P r).mp hr with
        | ⟨g, _, hreq⟩ =>
          rw [← hreq] at hh
          have hl := Head.lit.inj hh
          have hgp : g = p := congrArg Lit.fluent hl
          have hne : valOfLits Y g = !(w p) := congrArg Lit.pos hl
          rw [hgp, hwp] at hne
          cases hvy : valOfLits Y p with
          | true => rw [hvy] at hne; exact Bool.noConfusion hne
          | false => rw [hvy] at hne; exact Bool.noConfusion hne
    have hCE_Q_w : IsCE Q (staticRules M.desc) w := extM_isCE_Q R K m qOrd hRO v Y hYcomp
    have hHeadsQ : TheoryHeadsIn Q (staticRules M.desc) := by
      intro r hr l hh
      match (mem_map_iff _ M.desc.staticLaws r).mp hr with
      | ⟨law, hlaw, hreq⟩ =>
        rw [← hreq] at hh
        match hStQ law hlaw with
        | ⟨l', hl', hlQ⟩ => exact (Head.lit.inj (Eq.trans hl'.symm hh)) ▸ hlQ
    have hCE_all : IsCE (F0 ++ (P ++ Q))
        (succ0Theory DK s ++ (basicFactRules P (valOfLits Y) ++ staticRules M.desc)) w := by
      apply (IsCE_append_disjoint hDisjF0_PQ
        (theoryHeads_append (wf_heads_in_all DK hWFK).1 (ordInertiaRules_heads_bodies DK s).1)
        (theoryHeads_append
          (basicFactRules_heads_bodies P (P ++ Q) (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) (valOfLits Y)).1
          (fun r hr l hh => (mem_append_iff P Q l.fluent).mpr (Or.inr (hHeadsQ r hr l hh))))).mpr
      exact ⟨hCE_K_w, (IsCE_append_disjoint hDisjPQ
        (basicFactRules_heads_bodies P P (fun _ h => h) (valOfLits Y)).1 hHeadsQ).mpr ⟨hCE_P_w, hCE_Q_w⟩⟩
    have hRulesEq : SameElems (singleStepTheory R K s (Action.load m) (K ++ [m]) Y)
        (succ0Theory DK s ++ (basicFactRules P (valOfLits Y) ++ staticRules M.desc)) := by
      intro r
      unfold singleStepTheory succ0Theory
      dsimp only
      rw [activeDesc_append_singleton,
          dynamicRulesRAT_nil_of_no_act DK (unionDesc DK M.desc) s (Action.load m) hNoDyn,
          inertiaRulesRAT_union_left DK M.desc s, List.append_nil]
      have hstU : staticRules (unionDesc DK M.desc) = staticRules DK ++ staticRules M.desc := by
        unfold staticRules unionDesc; exact List.map_append
      rw [hstU, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff,
          mem_append_iff, mem_append_iff, initRules_sameElems_basicFactRules hYcomp r]
      constructor
      · intro h
        cases h with
        | inl h1 => cases h1 with
          | inl h2 => cases h2 with
            | inl hsK => exact Or.inl (Or.inl hsK)
            | inr hsM => exact Or.inr (Or.inr hsM)
          | inr hiK => exact Or.inl (Or.inr hiK)
        | inr hbf => exact Or.inr (Or.inl hbf)
      · intro h
        cases h with
        | inl h1 => cases h1 with
          | inl hsK => exact Or.inl (Or.inl (Or.inl hsK))
          | inr hiK => exact Or.inl (Or.inr hiK)
        | inr h1 => cases h1 with
          | inl hbf => exact Or.inr hbf
          | inr hsM => exact Or.inl (Or.inl (Or.inr hsM))
    have hCEw : IsCE (activeDesc R (K ++ [m])).sig.allFluents
        (singleStepTheory R K s (Action.load m) (K ++ [m]) Y) w := by
      rw [activeDesc_append_singleton]
      exact (IsCE_congr_rules hDomEq hRulesEq).mpr hCE_all
    have hYbas : InitInBasic (activeDesc R (K ++ [m])) Y := fun l hl => by
      rw [activeDesc_append_singleton]
      exact (mem_append_iff _ _ _).mpr (Or.inr ((mem_filter_iff _ _ l.fluent).mp (hYcomp.1 l hl)).1)
    have hAdmW : isAdmissibleDesc (activeDesc R (K ++ [m])) w :=
      admissible_of_singleStep_IsCE R K (K ++ [m]) s w (Action.load m) Y
        (by rw [activeDesc_append_singleton]; exact unionDesc_basic_disjoint_defined DK M.desc hWFK hWFM hCompat)
        hYbas hCEw
    refine ⟨hAdmS, hAdmW, hEna, hNextEq.symm, Y, ?_, hCEw⟩
    rw [combinedInit_load R K m hmNotK s]
    exact hYmem
  refine ⟨hMain, ?_⟩
  match hInit.1 with
  | ⟨Y, hYmem⟩ =>
    exact ⟨extM M.desc qOrd s Y, hMain s Y (self_in_Succ0 DK s hAdmS) hYmem⟩

/-! ### T4 Sharpness Witness: Violating Condition (iii) Destroys Core Transition Preservation -/

/-- Counterexample to Theorem 2 when Condition (iii) is violated: calculator-like module
    adds `nonexecutable finishTask if reg` (`act = ord 0`, `taskDone = 0`, `reg = 1`, `ready = 2`). -/
def t4Cond3BlockingSystem : RATSystem :=
  { modules := [0]
    core :=
      { sig := { basicFluents := [0], definedFluents := [], actions := [Action.ord 0, Action.load 0, Action.unload 0] }
        staticLaws := []
        dynamicLaws := [⟨⟨0, true⟩, Formula.top, Action.ord 0, Formula.top⟩]
        nonExecLaws := [] }
    modOf := fun _ =>
      { id := 0
        desc :=
          { sig := { basicFluents := [0, 1], definedFluents := [2], actions := [Action.ord 0] }
            staticLaws :=
              [ ⟨Head.lit ⟨2, true⟩, Formula.and (Formula.atom 1) (Formula.neg (Formula.atom 0))⟩
              , ⟨Head.lit ⟨2, false⟩, Formula.or (Formula.neg (Formula.atom 1)) (Formula.atom 0)⟩
              ]
            dynamicLaws := []
            nonExecLaws := [⟨Action.ord 0, Formula.atom 1⟩] }
        initFn := fun _ => [[⟨1, true⟩]] } }

/-- **T4 Sharpness Witness:** Violating Condition (iii) (`nonexecutable finishTask if reg`)
    destroys core transition preservation: `finishTask` succeeds in the core from `{¬taskDone}`,
    yet is completely blocked when the module is active with `reg = true`. -/
theorem t4_cond3_blocking_violation_counterexample :
    ratStep t4Cond3BlockingSystem ⟨[], fun _ => false⟩ (Action.ord 0) ⟨[], fun _ => true⟩ ∧
    ∀ w : Valuation,
      ¬ ratStep t4Cond3BlockingSystem
          ⟨[0], fun f => decide (f = 1) || decide (f = 2)⟩ (Action.ord 0) ⟨[0], w⟩ := by
  constructor
  · refine ⟨(isAdmissibleDescBool_iff _ _).mp (by decide),
            (isAdmissibleDescBool_iff _ _).mp (by decide),
            rfl, rfl, [], List.Mem.head [], (isCE_iff_IsCE _ _ _).mp (by decide)⟩
  · intro w hst
    have hena : isEnabledRAT t4Cond3BlockingSystem [0] (Action.ord 0)
        (fun f => decide (f = 1) || decide (f = 2)) = true := hst.2.2.1
    have hfalse : isEnabledRAT t4Cond3BlockingSystem [0] (Action.ord 0)
        (fun f => decide (f = 1) || decide (f = 2)) = false := by decide
    rw [hfalse] at hena
    exact Bool.noConfusion hena

end ActionCert.Preservation
