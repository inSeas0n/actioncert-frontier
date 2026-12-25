/-
  ActionCert.CausalTranslation — T6 (Def. 6, Thm. 5, Cors. 2-3 & Phantom-Inertia Witness)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Formalizes Sections 6.1 and 6.2 of Jianmin Ji (arXiv:2611.12300):
  - Fixed ambient vocabulary `σ*`, visibility formulas `vis(f)` / `vis(ψ)` / `vis(a)`,
    and decoding functions `K_t(J)`, `s_t(J)` (Equations 11-12).
  - Definition 6 (a)-(g): explicit time-indexed causal theory `Gamma_h(R, C0, α)` with
    visibility-guarded static, dynamic, inertia, absent-fluent (`¬f^t ⇐ ¬vis(f)^t`),
    module-activation, and initializer-selector rules.
  - T6 (Theorem 5): Exact iff bijection between `h`-step RAT executions and decoded
    causally explained interpretations `J ∈ CE(Gamma_h)`.
  - T6 (Corollary 2): Fixed-module non-reconfiguring traces stay at fixed `K` and coincide
    with ordinary `D[K]` executions.
  - T6 (Corollary 3): Model-level bounded planning predicate `GammaPlanIsCE` (`∃ α, α.length = h ∧
    GammaIsCE R c0 α J`, capturing one chosen action per step) decodes to valid length-`h` RAT executions.
  - T6 Sharpness Witness: Dropping `vis(f)` inertia guards & absent-fluent rules permits
    phantom inertia (`reg^0 = true` leaking into `reg^1 = true` on `load(cal)`).
-/
import ActionCert.Commutativity

namespace ActionCert.CausalTranslation

open ConstellationCore
open ConstellationCore.CertComb
open ActionCert.Spec
open ActionCert.Syntax
open ActionCert.Semantics
open ActionCert.FixedAndUnique
open ActionCert.Preservation
open ActionCert.Commutativity

/-! ### Section 6.1: Fixed Vocabulary, Visibility Predicates & Configuration Decoding -/

/-- Ambient fluent list `F(Σ*)` of the finite RAT system `R`. -/
def ambientFluents (R : RATSystem) : List Fluent :=
  (activeDesc R R.modules).sig.allFluents

/-- Ambient basic fluent list `F^b(Σ*)` of `R`. -/
def ambientBasic (R : RATSystem) : List Fluent :=
  (activeDesc R R.modules).sig.basicFluents

/-- Ambient action list `A(Σ*)` of `R`. -/
def ambientActions (R : RATSystem) : List Action :=
  (activeDesc R R.modules).sig.actions

/-- Decoded active module list `K_t(J) = {M ∈ M | J ⊨ active_M^t}` (Equation 11). -/
def decodeK (R : RATSystem) (act : ModId → Bool) : List ModId :=
  R.modules.filter act

/-- Visibility test `vis(f)` evaluated at activation map `act` (Sec. 6.1). -/
def visFluent (R : RATSystem) (act : ModId → Bool) (f : Fluent) : Bool :=
  containsNat R.core.sig.allFluents f ||
  R.modules.any (fun m => act m && containsNat (R.modOf m).desc.sig.allFluents f)

/-- Visibility test for basic fluents `f ∈ F^b[K]`. -/
def visBasic (R : RATSystem) (act : ModId → Bool) (f : Fluent) : Bool :=
  containsNat R.core.sig.basicFluents f ||
  R.modules.any (fun m => act m && containsNat (R.modOf m).desc.sig.basicFluents f)

/-- Visibility test `vis(a)` for actions `a ∈ A[K]` (Sec. 6.1). -/
def visAction (R : RATSystem) (act : ModId → Bool) (a : Action) : Bool :=
  containsAct R.core.sig.actions a ||
  R.modules.any (fun m => act m && containsAct (R.modOf m).desc.sig.actions a)

/-- Formula visibility `vis(ψ) = ⋀_{f ∈ Fl(ψ)} vis(f)` via `ConstellationCore.CertComb.checkAll`. -/
def visFormula (R : RATSystem) (act : ModId → Bool) (φ : Formula) : Bool :=
  checkAll (visFluent R act) φ.fluents

/-- Exact equivalence `visBasic R act f = true ↔ f ∈ F^b[decodeK R act]`. -/
theorem visBasic_iff_mem_activeDesc (R : RATSystem) (act : ModId → Bool) (f : Fluent) :
    visBasic R act f = true ↔ f ∈ (activeDesc R (decodeK R act)).sig.basicFluents := by
  unfold visBasic decodeK
  rw [activeDesc_basic_mem]
  constructor
  · intro h
    cases bool_or_cases h with
    | inl hc => exact Or.inl ((containsNat_iff _ f).mp hc)
    | inr hm =>
      match (any_eq_true_iff _ R.modules).mp hm with
      | ⟨m, hmMod, hmb⟩ =>
        exact Or.inr ⟨m, (mem_filter_iff act R.modules m).mpr ⟨hmMod, bool_and_left hmb⟩,
          (containsNat_iff _ f).mp (bool_and_right hmb)⟩
  · intro h
    cases h with
    | inl hc => rw [(containsNat_iff _ f).mpr hc]; rfl
    | inr h2 =>
      match h2 with
      | ⟨m, hmK, hfM⟩ =>
        have ⟨hmMod, hactM⟩ := (mem_filter_iff act R.modules m).mp hmK
        have hany : R.modules.any (fun x => act x && containsNat (R.modOf x).desc.sig.basicFluents f) = true :=
          (any_eq_true_iff _ R.modules).mpr ⟨m, hmMod, by rw [hactM, (containsNat_iff _ f).mpr hfM]; rfl⟩
        rw [hany]
        cases containsNat R.core.sig.basicFluents f <;> rfl

/-- Exact equivalence `visFluent R act f = true ↔ f ∈ F[decodeK R act]`. -/
theorem visFluent_iff_mem_activeDesc (R : RATSystem) (act : ModId → Bool) (f : Fluent) :
    visFluent R act f = true ↔ f ∈ (activeDesc R (decodeK R act)).sig.allFluents := by
  unfold visFluent decodeK Signature.allFluents
  rw [mem_append_iff, activeDesc_basic_mem, activeDesc_defined_mem]
  constructor
  · intro h
    cases bool_or_cases h with
    | inl hc =>
      cases (mem_append_iff R.core.sig.basicFluents R.core.sig.definedFluents f).mp
          ((containsNat_iff _ f).mp hc) with
      | inl hb => exact Or.inl (Or.inl hb)
      | inr hd => exact Or.inr (Or.inl hd)
    | inr hm =>
      match (any_eq_true_iff _ R.modules).mp hm with
      | ⟨m, hmMod, hmb⟩ =>
        have hmK : m ∈ R.modules.filter act := (mem_filter_iff act R.modules m).mpr ⟨hmMod, bool_and_left hmb⟩
        cases (mem_append_iff _ _ f).mp ((containsNat_iff _ f).mp (bool_and_right hmb)) with
        | inl hb => exact Or.inl (Or.inr ⟨m, hmK, hb⟩)
        | inr hd => exact Or.inr (Or.inr ⟨m, hmK, hd⟩)
  · intro h
    cases h with
    | inl hb =>
      cases hb with
      | inl hbc =>
        rw [(containsNat_iff _ f).mpr ((mem_append_iff _ _ f).mpr (Or.inl hbc))]; rfl
      | inr hbm =>
        match hbm with
        | ⟨m, hmK, hfM⟩ =>
          have ⟨hmMod, hactM⟩ := (mem_filter_iff act R.modules m).mp hmK
          have hany : R.modules.any (fun x => act x && containsNat ((R.modOf x).desc.sig.basicFluents ++ (R.modOf x).desc.sig.definedFluents) f) = true :=
            (any_eq_true_iff _ R.modules).mpr ⟨m, hmMod,
              by rw [hactM, (containsNat_iff _ f).mpr ((mem_append_iff _ _ f).mpr (Or.inl hfM))]; rfl⟩
          rw [hany]; cases containsNat (R.core.sig.basicFluents ++ R.core.sig.definedFluents) f <;> rfl
    | inr hd =>
      cases hd with
      | inl hdc =>
        rw [(containsNat_iff _ f).mpr ((mem_append_iff _ _ f).mpr (Or.inr hdc))]; rfl
      | inr hdm =>
        match hdm with
        | ⟨m, hmK, hfM⟩ =>
          have ⟨hmMod, hactM⟩ := (mem_filter_iff act R.modules m).mp hmK
          have hany : R.modules.any (fun x => act x && containsNat ((R.modOf x).desc.sig.basicFluents ++ (R.modOf x).desc.sig.definedFluents) f) = true :=
            (any_eq_true_iff _ R.modules).mpr ⟨m, hmMod,
              by rw [hactM, (containsNat_iff _ f).mpr ((mem_append_iff _ _ f).mpr (Or.inr hfM))]; rfl⟩
          rw [hany]; cases containsNat (R.core.sig.basicFluents ++ R.core.sig.definedFluents) f <;> rfl

/-- Exact equivalence `visAction R act a = true ↔ a ∈ A[decodeK R act]`. -/
theorem visAction_iff_mem_activeDesc (R : RATSystem) (act : ModId → Bool) (a : Action) :
    visAction R act a = true ↔ a ∈ (activeDesc R (decodeK R act)).sig.actions := by
  unfold visAction decodeK
  rw [activeDesc_actions_mem]
  constructor
  · intro h
    cases bool_or_cases h with
    | inl hc => exact Or.inl ((containsAct_iff _ a).mp hc)
    | inr hm =>
      match (any_eq_true_iff _ R.modules).mp hm with
      | ⟨m, hmMod, hmb⟩ =>
        exact Or.inr ⟨m, (mem_filter_iff act R.modules m).mpr ⟨hmMod, bool_and_left hmb⟩,
          (containsAct_iff _ a).mp (bool_and_right hmb)⟩
  · intro h
    cases h with
    | inl hc => rw [(containsAct_iff _ a).mpr hc]; rfl
    | inr h2 =>
      match h2 with
      | ⟨m, hmK, haM⟩ =>
        have ⟨hmMod, hactM⟩ := (mem_filter_iff act R.modules m).mp hmK
        have hany : R.modules.any (fun x => act x && containsAct (R.modOf x).desc.sig.actions a) = true :=
          (any_eq_true_iff _ R.modules).mpr ⟨m, hmMod, by rw [hactM, (containsAct_iff _ a).mpr haM]; rfl⟩
        rw [hany]; cases containsAct R.core.sig.actions a <;> rfl

/-! ### Section 6.2: Definition 6 Translated Causal Theory `Gamma_h(R, C0, α)` -/

/-- Interpretation `J` of the translated horizon-`h` causal theory `Gamma_h`. -/
structure GammaInterp where
  actAt : Nat → ModId → Bool
  flAt : Nat → Fluent → Bool
  occAt : Nat → Action → Bool
  selAt : Nat → List Lit

/-- Decoded RAT configuration `<K_t(J), s_t(J)>` at time `t` (Equations 11-12). -/
def decodeConfig (R : RATSystem) (J : GammaInterp) (t : Nat) : RATConfig :=
  ⟨decodeK R (J.actAt t), J.flAt t⟩

/-- Module activation transition law from Definition 6(e): next value of `active_m^{t+1}`. -/
def nextActBit (act : ModId → Bool) (a : Action) (m : ModId) : Bool :=
  match a with
  | Action.ord _ => act m
  | Action.load m' => if decide (m = m') then true else act m
  | Action.unload m' => if decide (m = m') then false else act m

/-- Causal rules of Definition 6(c), (d), (f), (g) evaluated for time `t + 1` fluents over `Σ*`. -/
def gammaStepFluentRules (R : RATSystem) (actT : ModId → Bool) (flT : Valuation)
    (a : Action) (actNext : ModId → Bool) (Y : List Lit) : CausalTheory :=
  let guardF (b : Bool) (φ : Formula) : Formula := if b then φ else Formula.bot
  -- (c) Static laws guarded by `active_M^{t+1}` (core + all optional modules)
  let staticCore : CausalTheory :=
    R.core.staticLaws.map (fun r => ⟨r.head, r.cond⟩)
  let staticMods : CausalTheory :=
    R.modules.flatMap (fun m =>
      (R.modOf m).desc.staticLaws.map (fun r => ⟨r.head, guardF (actNext m) r.cond⟩))
  -- (d) Dynamic laws guarded by `active_M^t ∧ a^t ∧ φ^t ∧ ψ^{t+1} ∧ vis(ψ)^{t+1} ∧ vis(fl(ℓ))^{t+1}`
  let dynCore : CausalTheory :=
    R.core.dynamicLaws.map (fun r =>
      let cond := decide (r.act = a) && r.afterCond.eval flT &&
                  visFormula R actNext r.ifCond && visBasic R actNext r.head.fluent
      ⟨Head.lit r.head, guardF cond r.ifCond⟩)
  let dynMods : CausalTheory :=
    R.modules.flatMap (fun m =>
      (R.modOf m).desc.dynamicLaws.map (fun r =>
        let cond := actT m && decide (r.act = a) && r.afterCond.eval flT &&
                    visFormula R actNext r.ifCond && visBasic R actNext r.head.fluent
        ⟨Head.lit r.head, guardF cond r.ifCond⟩))
  -- (f1) Visibility-guarded inertia `τ_{t+1}(ℓ) ⇐ τ_t(ℓ) ∧ τ_{t+1}(ℓ) ∧ vis(f)^t ∧ vis(f)^{t+1}`
  let inertiaAll : CausalTheory :=
    (ambientBasic R).map (fun f =>
      let visBoth := visBasic R actT f && visBasic R actNext f
      ⟨Head.lit ⟨f, flT f⟩, guardF visBoth (Formula.ofLit ⟨f, flT f⟩)⟩)
  -- (f2) Absent-fluent rule `¬f^{t+1} ⇐ ¬vis(f)^{t+1}`
  let absentAll : CausalTheory :=
    (ambientFluents R).map (fun f =>
      ⟨Head.lit ⟨f, false⟩, guardF (!(visFluent R actNext f)) Formula.top⟩)
  -- (g) Initializer selector rules `τ_{t+1}(ℓ) ⇐ q_{C,M,Y}^t`
  let initAll : CausalTheory := initRules Y
  staticCore ++ staticMods ++ dynCore ++ dynMods ++ inertiaAll ++ absentAll ++ initAll

/-- System-level well-formedness required for Definition 6: all module IDs valid, every
    active description well-formed, compatible signatures, and `Init_M(s)` assigns only `F^b_M`. -/
def ValidRATSystem (R : RATSystem) : Prop :=
  NoDupFluents R.modules ∧
  WellFormedDesc R.core ∧
  (∀ m, m ∈ R.modules → WellFormedDesc (R.modOf m).desc) ∧
  (∀ K, (∀ m, m ∈ K → m ∈ R.modules) → WellFormedDesc (activeDesc R K)) ∧
  (∀ K m, (∀ x, x ∈ K → x ∈ R.modules) → m ∈ R.modules → m ∉ K →
    (∀ u v, AgreeOn (activeDesc R K).sig.allFluents u v → (R.modOf m).initFn u = (R.modOf m).initFn v) ∧
    (∀ s Y, Y ∈ (R.modOf m).initFn s →
      ∀ l, l ∈ Y → l.fluent ∈ (R.modOf m).desc.sig.basicFluents))

theorem mem_flatMap_iff {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (y : β), y ∈ xs.flatMap f ↔ ∃ x, x ∈ xs ∧ y ∈ f x
  | [], _ => ⟨(fun h => by cases h), (fun ⟨_, hx, _⟩ => by cases hx)⟩
  | hd :: tl, y => by
    show y ∈ f hd ++ tl.flatMap f ↔ _
    rw [mem_append_iff, mem_flatMap_iff f tl y]
    constructor
    · intro h
      cases h with
      | inl h1 => exact ⟨hd, List.Mem.head tl, h1⟩
      | inr h2 => match h2 with | ⟨x, hx, hy⟩ => exact ⟨x, List.Mem.tail hd hx, hy⟩
    · intro ⟨x, hx, hy⟩
      cases hx with
      | head => exact Or.inl hy
      | tail _ htl => exact Or.inr ⟨x, htl, hy⟩

/-- Core Theorem 5 Reduct-Correspondence Lemma (Section 6.2 Proof sketch (ii)-(iii)):
    Evaluating the time-`(t+1)` translated causal rules `gammaStepFluentRules` over the fixed
    ambient vocabulary `F(Σ*)` coincides **exactly** with setting absent fluents to `false`
    and satisfying the single-step RAT causal theory `T_{K_t, s_t, a_t, K_{t+1}, Y}` on `F[K_{t+1}]`. -/
theorem gammaStepFluentRules_iff_singleStep (R : RATSystem)
    (hValid : ValidRATSystem R)
    (actT actNext : ModId → Bool) (flT flNext : Valuation)
    (a : Action) (Y : List Lit)
    (hYVis : ∀ l, l ∈ Y → l.fluent ∈ (activeDesc R (decodeK R actNext)).sig.basicFluents) :
    IsCE (ambientFluents R) (gammaStepFluentRules R actT flT a actNext Y) flNext ↔
    ((∀ f, f ∈ ambientFluents R → visFluent R actNext f = false → flNext f = false) ∧
     IsCE (activeDesc R (decodeK R actNext)).sig.allFluents
       (singleStepTheory R (decodeK R actT) flT a (decodeK R actNext) Y) flNext) := by
  let Kt := decodeK R actT
  let Kn := decodeK R actNext
  let Dt := activeDesc R Kt
  let Dn := activeDesc R Kn
  have hKnSub : ∀ m, m ∈ Kn → m ∈ R.modules := fun m hm => ((mem_filter_iff actNext R.modules m).mp hm).1
  have hKtSub : ∀ m, m ∈ Kt → m ∈ R.modules := fun m hm => ((mem_filter_iff actT R.modules m).mp hm).1
  have hSubAmb : ∀ f, f ∈ Dn.sig.allFluents → f ∈ ambientFluents R := by
    intro f hf
    unfold ambientFluents Signature.allFluents at hf ⊢
    rw [mem_append_iff] at hf ⊢
    cases hf with
    | inl hb =>
      rw [activeDesc_basic_mem] at hb ⊢
      cases hb with
      | inl hc => exact Or.inl (Or.inl hc)
      | inr h2 => match h2 with | ⟨m, hm, hfm⟩ => exact Or.inl (Or.inr ⟨m, hKnSub m hm, hfm⟩)
    | inr hd =>
      rw [activeDesc_defined_mem] at hd ⊢
      cases hd with
      | inl hc => exact Or.inr (Or.inl hc)
      | inr h2 => match h2 with | ⟨m, hm, hfm⟩ => exact Or.inr (Or.inr ⟨m, hKnSub m hm, hfm⟩)
  have hSubBasicAmb : ∀ f, f ∈ Dt.sig.basicFluents → f ∈ ambientBasic R := by
    intro f hf
    unfold ambientBasic
    rw [activeDesc_basic_mem] at hf ⊢
    cases hf with
    | inl hc => exact Or.inl hc
    | inr h2 => match h2 with | ⟨m, hm, hfm⟩ => exact Or.inr ⟨m, hKtSub m hm, hfm⟩
  -- Key observation: for every rule `r ∈ gammaStepFluentRules`, its body evaluates to `true` at `flNext`
  -- iff either (1) it is an absent-fluent rule `¬f ⇐ ⊤` for an invisible `f`, OR
  -- (2) there is a matching rule with the SAME head in `singleStepTheory` whose body is `true` at `flNext`!
  have hGuardTrue : ∀ (b : Bool) (φ : Formula), (if b then φ else Formula.bot).eval flNext = true ↔
      b = true ∧ φ.eval flNext = true := by
    intro b φ
    cases b with
    | true => exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
    | false => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
  have hTargetAppEq : ∀ (r : DynamicLaw),
      (visFormula R actNext r.ifCond && visBasic R actNext r.head.fluent) = targetApplicable Dn r := by
    intro r
    unfold visFormula targetApplicable listSubset
    have h1 : checkAll (visFluent R actNext) r.ifCond.fluents =
        checkAll (fun f => containsNat Dn.sig.allFluents f) r.ifCond.fluents := by
      suffices ∀ fs : List Fluent,
          checkAll (visFluent R actNext) fs = checkAll (fun f => containsNat Dn.sig.allFluents f) fs from
        this r.ifCond.fluents
      intro fs
      induction fs with
      | nil => rfl
      | cons hd tl ih =>
        have hhd : visFluent R actNext hd = containsNat Dn.sig.allFluents hd := by
          cases hv : visFluent R actNext hd with
          | true => exact ((containsNat_iff _ _).mpr ((visFluent_iff_mem_activeDesc R actNext hd).mp hv)).symm
          | false =>
            exact ((containsNat_false_iff _ _).mpr fun hm => by
              have ht := (visFluent_iff_mem_activeDesc R actNext hd).mpr hm
              rw [hv] at ht; exact Bool.noConfusion ht).symm
        show (visFluent R actNext hd && checkAll (visFluent R actNext) tl) =
             (containsNat Dn.sig.allFluents hd && checkAll (fun f => containsNat Dn.sig.allFluents f) tl)
        rw [hhd, ih]
    have h2 : visBasic R actNext r.head.fluent = containsNat Dn.sig.basicFluents r.head.fluent := by
      cases hv : visBasic R actNext r.head.fluent with
      | true => exact ((containsNat_iff _ _).mpr ((visBasic_iff_mem_activeDesc R actNext _).mp hv)).symm
      | false =>
        exact ((containsNat_false_iff _ _).mpr fun hm => by
          have ht := (visBasic_iff_mem_activeDesc R actNext _).mpr hm
          rw [hv] at ht; exact Bool.noConfusion ht).symm
    rw [h1, h2]
    cases containsNat Dn.sig.basicFluents r.head.fluent <;>
      cases checkAll (fun f => containsNat Dn.sig.allFluents f) r.ifCond.fluents <;> rfl
  -- Exact active-head correspondence between `gammaStepFluentRules` and `singleStepTheory`!
  have hGammaBotIff :
      (∃ r, r ∈ gammaStepFluentRules R actT flT a actNext Y ∧ r.head = Head.bot ∧ r.body.eval flNext = true) ↔
      (∃ r, r ∈ singleStepTheory R Kt flT a Kn Y ∧ r.head = Head.bot ∧ r.body.eval flNext = true) := by
    constructor
    · intro ⟨r, hr, hh, hb⟩
      unfold gammaStepFluentRules at hr
      dsimp only at hr
      rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff] at hr
      cases hr with
      | inr hinit =>
        match (mem_map_iff _ Y r).mp hinit with
        | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
      | inl hr1 => cases hr1 with
        | inr habs =>
          match (mem_map_iff _ _ r).mp habs with
          | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
        | inl hr2 => cases hr2 with
          | inr hin =>
            match (mem_map_iff _ _ r).mp hin with
            | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
          | inl hr3 => cases hr3 with
            | inr hdM =>
              match (mem_flatMap_iff _ R.modules r).mp hdM with
              | ⟨_, _, hm⟩ =>
                match (mem_map_iff _ _ r).mp hm with
                | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
            | inl hr4 => cases hr4 with
              | inr hdC =>
                match (mem_map_iff _ _ r).mp hdC with
                | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
              | inl hr5 => cases hr5 with
                | inl hsC =>
                  match (mem_map_iff _ R.core.staticLaws r).mp hsC with
                  | ⟨law, hlaw, hreq⟩ =>
                    rw [← hreq] at hh hb
                    have hlawDn : law ∈ Dn.staticLaws := (activeDesc_static_mem R Kn law).mpr (Or.inl hlaw)
                    refine ⟨⟨law.head, law.cond⟩, ?_, hh, hb⟩
                    unfold singleStepTheory; dsimp only
                    exact (mem_append_iff _ _ _).mpr (Or.inl ((mem_append_iff _ _ _).mpr
                      (Or.inl ((mem_append_iff _ _ _).mpr (Or.inl ((mem_map_iff _ _ _).mpr ⟨law, hlawDn, rfl⟩))))))
                | inr hsM =>
                  match (mem_flatMap_iff _ R.modules r).mp hsM with
                  | ⟨m, hmMod, hrM⟩ =>
                    match (mem_map_iff _ _ r).mp hrM with
                    | ⟨law, hlaw, hreq⟩ =>
                      rw [← hreq] at hh hb
                      have ⟨hactM, hcondT⟩ := (hGuardTrue (actNext m) law.cond).mp hb
                      have hmKn : m ∈ Kn := (mem_filter_iff actNext R.modules m).mpr ⟨hmMod, hactM⟩
                      have hlawDn : law ∈ Dn.staticLaws :=
                        (activeDesc_static_mem R Kn law).mpr (Or.inr ⟨m, hmKn, hlaw⟩)
                      refine ⟨⟨law.head, law.cond⟩, ?_, hh, hcondT⟩
                      unfold singleStepTheory; dsimp only
                      exact (mem_append_iff _ _ _).mpr (Or.inl ((mem_append_iff _ _ _).mpr
                        (Or.inl ((mem_append_iff _ _ _).mpr (Or.inl ((mem_map_iff _ _ _).mpr ⟨law, hlawDn, rfl⟩))))))
    · intro ⟨r, hr, hh, hb⟩
      unfold singleStepTheory at hr; dsimp only at hr
      rw [mem_append_iff, mem_append_iff, mem_append_iff] at hr
      cases hr with
      | inr hinit =>
        match (mem_map_iff _ Y r).mp hinit with
        | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
      | inl hr1 => cases hr1 with
        | inr hin =>
          match (mem_map_iff _ _ r).mp hin with
          | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
        | inl hr2 => cases hr2 with
          | inr hdyn =>
            match (mem_map_iff _ _ r).mp hdyn with
            | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
          | inl hst =>
            match (mem_map_iff _ Dn.staticLaws r).mp hst with
            | ⟨law, hlawDn, hreq⟩ =>
              rw [← hreq] at hh hb
              cases (activeDesc_static_mem R Kn law).mp hlawDn with
              | inl hlawC =>
                refine ⟨⟨law.head, law.cond⟩, ?_, hh, hb⟩
                unfold gammaStepFluentRules; dsimp only
                rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
                exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ((mem_map_iff _ _ _).mpr ⟨law, hlawC, rfl⟩))))))
              | inr h2 =>
                match h2 with
                | ⟨m, hmKn, hlawM⟩ =>
                  have ⟨hmMod, hactM⟩ := (mem_filter_iff actNext R.modules m).mp hmKn
                  refine ⟨⟨law.head, if actNext m then law.cond else Formula.bot⟩, ?_, hh,
                    (hGuardTrue (actNext m) law.cond).mpr ⟨hactM, hb⟩⟩
                  unfold gammaStepFluentRules; dsimp only
                  rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
                  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                    ((mem_flatMap_iff _ R.modules _).mpr ⟨m, hmMod, (mem_map_iff _ _ _).mpr ⟨law, hlawM, rfl⟩⟩))))))
  have hGammaLitIff : ∀ (l : Lit),
      (∃ r, r ∈ gammaStepFluentRules R actT flT a actNext Y ∧ r.head = Head.lit l ∧ r.body.eval flNext = true) ↔
      ((l.fluent ∈ ambientFluents R ∧ visFluent R actNext l.fluent = false ∧ l.pos = false) ∨
       (∃ r, r ∈ singleStepTheory R Kt flT a Kn Y ∧ r.head = Head.lit l ∧ r.body.eval flNext = true)) := by
    intro l
    constructor
    · intro ⟨r, hr, hh, hb⟩
      unfold gammaStepFluentRules at hr; dsimp only at hr
      rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff] at hr
      cases hr with
      | inr hinit =>
        refine Or.inr ⟨r, ?_, hh, hb⟩
        unfold singleStepTheory; dsimp only
        exact (mem_append_iff _ _ r).mpr (Or.inr hinit)
      | inl hr1 => cases hr1 with
        | inr habs =>
          match (mem_map_iff _ (ambientFluents R) r).mp habs with
          | ⟨f, hfAmb, hreq⟩ =>
            rw [← hreq] at hh hb
            have hle := Head.lit.inj hh
            have hfl : f = l.fluent := congrArg Lit.fluent hle
            have hpos : false = l.pos := congrArg Lit.pos hle
            have hnb := ((hGuardTrue (!(visFluent R actNext f)) Formula.top).mp hb).1
            have hvf : visFluent R actNext f = false := by
              cases hv : visFluent R actNext f with
              | false => rfl
              | true => rw [hv] at hnb; exact Bool.noConfusion hnb
            exact Or.inl ⟨hfl ▸ hfAmb, hfl ▸ hvf, hpos.symm⟩
        | inl hr2 => cases hr2 with
          | inr hin =>
            match (mem_map_iff _ (ambientBasic R) r).mp hin with
            | ⟨f, _, hreq⟩ =>
              rw [← hreq] at hh hb
              have ⟨hvb, hof⟩ := (hGuardTrue (visBasic R actT f && visBasic R actNext f) (Formula.ofLit ⟨f, flT f⟩)).mp hb
              have hfKt : f ∈ Dt.sig.basicFluents := (visBasic_iff_mem_activeDesc R actT f).mp (bool_and_left hvb)
              have hfKn : f ∈ Dn.sig.basicFluents := (visBasic_iff_mem_activeDesc R actNext f).mp (bool_and_right hvb)
              refine Or.inr ⟨⟨Head.lit ⟨f, flT f⟩, Formula.ofLit ⟨f, flT f⟩⟩, ?_, hh, hof⟩
              unfold singleStepTheory inertiaRulesRAT; dsimp only
              refine (mem_append_iff _ _ _).mpr (Or.inl ((mem_append_iff _ _ _).mpr (Or.inr ?_)))
              exact (mem_map_iff _ _ _).mpr ⟨f, (mem_filter_iff _ _ f).mpr ⟨hfKt, (containsNat_iff _ f).mpr hfKn⟩, rfl⟩
          | inl hr3 => cases hr3 with
            | inr hdM =>
              match (mem_flatMap_iff _ R.modules r).mp hdM with
              | ⟨m, hmMod, hrM⟩ =>
                match (mem_map_iff _ _ r).mp hrM with
                | ⟨law, hlaw, hreq⟩ =>
                  rw [← hreq] at hh hb
                  have ⟨hcond, hifT⟩ := (hGuardTrue _ law.ifCond).mp hb
                  have h1234 := bool_and_left hcond
                  have hvb := bool_and_right hcond
                  have h123 := bool_and_left h1234
                  have hvf := bool_and_right h1234
                  have h12 := bool_and_left h123
                  have haft := bool_and_right h123
                  have hactM := bool_and_left h12
                  have hactEq := bool_and_right h12
                  have hmKt : m ∈ Kt := (mem_filter_iff actT R.modules m).mpr ⟨hmMod, hactM⟩
                  have hlawDt : law ∈ Dt.dynamicLaws := (activeDesc_dynamic_mem R Kt law).mpr (Or.inr ⟨m, hmKt, hlaw⟩)
                  have hta : targetApplicable Dn law = true := by
                    rw [← hTargetAppEq law, hvf, hvb]; rfl
                  refine Or.inr ⟨⟨Head.lit law.head, law.ifCond⟩, ?_, hh, hifT⟩
                  unfold singleStepTheory dynamicRulesRAT; dsimp only
                  refine (mem_append_iff _ _ _).mpr (Or.inl ((mem_append_iff _ _ _).mpr
                    (Or.inl ((mem_append_iff _ _ _).mpr (Or.inr ?_)))))
                  exact (mem_map_iff _ _ _).mpr ⟨law, (mem_filter_iff _ _ law).mpr
                    ⟨hlawDt, by rw [hactEq, haft, hta]; rfl⟩, rfl⟩
            | inl hr4 => cases hr4 with
              | inr hdC =>
                match (mem_map_iff _ _ r).mp hdC with
                | ⟨law, hlaw, hreq⟩ =>
                  rw [← hreq] at hh hb
                  have ⟨hcond, hifT⟩ := (hGuardTrue _ law.ifCond).mp hb
                  have h123 := bool_and_left hcond
                  have hvb := bool_and_right hcond
                  have h12 := bool_and_left h123
                  have hvf := bool_and_right h123
                  have hactEq := bool_and_left h12
                  have haft := bool_and_right h12
                  have hlawDt : law ∈ Dt.dynamicLaws := (activeDesc_dynamic_mem R Kt law).mpr (Or.inl hlaw)
                  have hta : targetApplicable Dn law = true := by
                    rw [← hTargetAppEq law, hvf, hvb]; rfl
                  refine Or.inr ⟨⟨Head.lit law.head, law.ifCond⟩, ?_, hh, hifT⟩
                  unfold singleStepTheory dynamicRulesRAT; dsimp only
                  refine (mem_append_iff _ _ _).mpr (Or.inl ((mem_append_iff _ _ _).mpr
                    (Or.inl ((mem_append_iff _ _ _).mpr (Or.inr ?_)))))
                  exact (mem_map_iff _ _ _).mpr ⟨law, (mem_filter_iff _ _ law).mpr
                    ⟨hlawDt, by rw [hactEq, haft, hta]; rfl⟩, rfl⟩
              | inl hr5 => cases hr5 with
                | inl hsC =>
                  match (mem_map_iff _ R.core.staticLaws r).mp hsC with
                  | ⟨law, hlaw, hreq⟩ =>
                    rw [← hreq] at hh hb
                    have hlawDn : law ∈ Dn.staticLaws := (activeDesc_static_mem R Kn law).mpr (Or.inl hlaw)
                    refine Or.inr ⟨⟨law.head, law.cond⟩, ?_, hh, hb⟩
                    unfold singleStepTheory; dsimp only
                    exact (mem_append_iff _ _ _).mpr (Or.inl ((mem_append_iff _ _ _).mpr
                      (Or.inl ((mem_append_iff _ _ _).mpr (Or.inl ((mem_map_iff _ _ _).mpr ⟨law, hlawDn, rfl⟩))))))
                | inr hsM =>
                  match (mem_flatMap_iff _ R.modules r).mp hsM with
                  | ⟨m, hmMod, hrM⟩ =>
                    match (mem_map_iff _ _ r).mp hrM with
                    | ⟨law, hlaw, hreq⟩ =>
                      rw [← hreq] at hh hb
                      have ⟨hactM, hcondT⟩ := (hGuardTrue (actNext m) law.cond).mp hb
                      have hmKn : m ∈ Kn := (mem_filter_iff actNext R.modules m).mpr ⟨hmMod, hactM⟩
                      have hlawDn : law ∈ Dn.staticLaws := (activeDesc_static_mem R Kn law).mpr (Or.inr ⟨m, hmKn, hlaw⟩)
                      refine Or.inr ⟨⟨law.head, law.cond⟩, ?_, hh, hcondT⟩
                      unfold singleStepTheory; dsimp only
                      exact (mem_append_iff _ _ _).mpr (Or.inl ((mem_append_iff _ _ _).mpr
                        (Or.inl ((mem_append_iff _ _ _).mpr (Or.inl ((mem_map_iff _ _ _).mpr ⟨law, hlawDn, rfl⟩))))))
    · intro h
      cases h with
      | inl habs =>
        have ⟨hfAmb, hvf, hpos⟩ := habs
        refine ⟨⟨Head.lit ⟨l.fluent, false⟩, if !(visFluent R actNext l.fluent) then Formula.top else Formula.bot⟩, ?_,
          by cases l; dsimp only at hpos ⊢; rw [hpos], by rw [hvf]; rfl⟩
        unfold gammaStepFluentRules; dsimp only
        rw [mem_append_iff, mem_append_iff]
        exact Or.inl (Or.inr ((mem_map_iff _ (ambientFluents R) _).mpr ⟨l.fluent, hfAmb, rfl⟩))
      | inr hst =>
        match hst with
        | ⟨r, hr, hh, hb⟩ =>
          unfold singleStepTheory at hr; dsimp only at hr
          rw [mem_append_iff, mem_append_iff, mem_append_iff] at hr
          cases hr with
          | inr hinit =>
            refine ⟨r, ?_, hh, hb⟩
            unfold gammaStepFluentRules; dsimp only
            exact (mem_append_iff _ _ r).mpr (Or.inr hinit)
          | inl hr1 => cases hr1 with
            | inr hin =>
              match (mem_map_iff _ _ r).mp hin with
              | ⟨f, hff, hreq⟩ =>
                rw [← hreq] at hh hb
                have ⟨hfKt, hfKnC⟩ := (mem_filter_iff _ _ f).mp hff
                have hfKn : f ∈ Dn.sig.basicFluents := (containsNat_iff _ f).mp hfKnC
                have hvt : visBasic R actT f = true := (visBasic_iff_mem_activeDesc R actT f).mpr hfKt
                have hvn : visBasic R actNext f = true := (visBasic_iff_mem_activeDesc R actNext f).mpr hfKn
                refine ⟨⟨Head.lit ⟨f, flT f⟩, if visBasic R actT f && visBasic R actNext f then Formula.ofLit ⟨f, flT f⟩ else Formula.bot⟩,
                  ?_, hh, by rw [hvt, hvn]; exact hb⟩
                unfold gammaStepFluentRules; dsimp only
                rw [mem_append_iff, mem_append_iff, mem_append_iff]
                exact Or.inl (Or.inl (Or.inr ((mem_map_iff _ (ambientBasic R) _).mpr ⟨f, hSubBasicAmb f hfKt, rfl⟩)))
            | inl hr2 => cases hr2 with
              | inr hdyn =>
                match (mem_map_iff _ _ r).mp hdyn with
                | ⟨law, hlf, hreq⟩ =>
                  rw [← hreq] at hh hb
                  have ⟨hlawDt, hfc⟩ := (mem_filter_iff _ _ law).mp hlf
                  have hactEq := bool_and_left (bool_and_left hfc)
                  have haft := bool_and_right (bool_and_left hfc)
                  have hta : targetApplicable Dn law = true := bool_and_right hfc
                  have hvis2 : (visFormula R actNext law.ifCond && visBasic R actNext law.head.fluent) = true := by
                    rw [hTargetAppEq law]; exact hta
                  have hvf := bool_and_left hvis2
                  have hvb := bool_and_right hvis2
                  cases (activeDesc_dynamic_mem R Kt law).mp hlawDt with
                  | inl hlawC =>
                    refine ⟨⟨Head.lit law.head,
                      if decide (law.act = a) && law.afterCond.eval flT && visFormula R actNext law.ifCond && visBasic R actNext law.head.fluent
                      then law.ifCond else Formula.bot⟩, ?_, hh, by rw [hactEq, haft, hvf, hvb]; exact hb⟩
                    unfold gammaStepFluentRules; dsimp only
                    rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
                    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ((mem_map_iff _ _ _).mpr ⟨law, hlawC, rfl⟩)))))
                  | inr h2 =>
                    match h2 with
                    | ⟨m, hmKt, hlawM⟩ =>
                      have ⟨hmMod, hactM⟩ := (mem_filter_iff actT R.modules m).mp hmKt
                      refine ⟨⟨Head.lit law.head,
                        if actT m && decide (law.act = a) && law.afterCond.eval flT && visFormula R actNext law.ifCond && visBasic R actNext law.head.fluent
                        then law.ifCond else Formula.bot⟩, ?_, hh, by rw [hactM, hactEq, haft, hvf, hvb]; exact hb⟩
                      unfold gammaStepFluentRules; dsimp only
                      rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
                      exact Or.inl (Or.inl (Or.inl (Or.inr
                        ((mem_flatMap_iff _ R.modules _).mpr ⟨m, hmMod, (mem_map_iff _ _ _).mpr ⟨law, hlawM, rfl⟩⟩))))
              | inl hst =>
                match (mem_map_iff _ Dn.staticLaws r).mp hst with
                | ⟨law, hlawDn, hreq⟩ =>
                  rw [← hreq] at hh hb
                  cases (activeDesc_static_mem R Kn law).mp hlawDn with
                  | inl hlawC =>
                    refine ⟨⟨law.head, law.cond⟩, ?_, hh, hb⟩
                    unfold gammaStepFluentRules; dsimp only
                    rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
                    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ((mem_map_iff _ _ _).mpr ⟨law, hlawC, rfl⟩))))))
                  | inr h2 =>
                    match h2 with
                    | ⟨m, hmKn, hlawM⟩ =>
                      have ⟨hmMod, hactM⟩ := (mem_filter_iff actNext R.modules m).mp hmKn
                      refine ⟨⟨law.head, if actNext m then law.cond else Formula.bot⟩, ?_, hh, by rw [hactM]; exact hb⟩
                      unfold gammaStepFluentRules; dsimp only
                      rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
                      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                        ((mem_flatMap_iff _ R.modules _).mpr ⟨m, hmMod, (mem_map_iff _ _ _).mpr ⟨law, hlawM, rfl⟩⟩))))))
  -- Single-step rules ONLY have heads inside Dn.sig.allFluents!
  have hSingleHeads : TheoryHeadsIn Dn.sig.allFluents (singleStepTheory R Kt flT a Kn Y) := by
    have hWFDn : WellFormedDesc Dn := hValid.2.2.2.1 Kn hKnSub
    intro r hr l hh
    unfold singleStepTheory at hr; dsimp only at hr
    rw [mem_append_iff, mem_append_iff, mem_append_iff] at hr
    cases hr with
    | inr hinit =>
      match (mem_map_iff _ Y r).mp hinit with
      | ⟨l', hl'Y, hreq⟩ =>
        rw [← hreq] at hh
        exact (mem_append_iff _ _ _).mpr (Or.inl ((Head.lit.inj hh) ▸ hYVis l' hl'Y))
    | inl hr1 => cases hr1 with
      | inr hin =>
        match (mem_map_iff _ _ r).mp hin with
        | ⟨g, hg, hreq⟩ =>
          rw [← hreq] at hh
          have hgb := (containsNat_iff Dn.sig.basicFluents g).mp ((mem_filter_iff _ _ g).mp hg).2
          exact (mem_append_iff _ _ _).mpr (Or.inl ((congrArg Lit.fluent (Head.lit.inj hh)) ▸ hgb))
      | inl hr2 => cases hr2 with
        | inr hdyn =>
          match (mem_map_iff _ _ r).mp hdyn with
          | ⟨law, hlf, hreq⟩ =>
            rw [← hreq] at hh
            have hta := bool_and_right ((mem_filter_iff _ _ law).mp hlf).2
            have hlb := (containsNat_iff Dn.sig.basicFluents law.head.fluent).mp (bool_and_left hta)
            exact (mem_append_iff _ _ _).mpr (Or.inl ((congrArg Lit.fluent (Head.lit.inj hh)) ▸ hlb))
        | inl hst =>
          match (mem_map_iff _ Dn.staticLaws r).mp hst with
          | ⟨law, hlawDn, hreq⟩ =>
            rw [← hreq] at hh
            exact (hWFDn.2.1 law hlawDn).1 l hh
  constructor
  · intro ⟨hGbot, hGat⟩
    have hAbsFalse : ∀ f, f ∈ ambientFluents R → visFluent R actNext f = false → flNext f = false := by
      intro f hfAmb hvf
      have ⟨_, hno⟩ := hGat f hfAmb
      cases hfn : flNext f with
      | false => rfl
      | true =>
        have hex : ∃ r, r ∈ gammaStepFluentRules R actT flT a actNext Y ∧
            r.head = Head.lit ⟨f, false⟩ ∧ r.body.eval flNext = true :=
          (hGammaLitIff ⟨f, false⟩).mpr (Or.inl ⟨hfAmb, hvf, rfl⟩)
        match hex with
        | ⟨r, hr, hh, hb⟩ =>
          have hcontra := hno r hr (by rw [hfn]; exact hh)
          rw [hcontra] at hb; exact Bool.noConfusion hb
    refine ⟨hAbsFalse, ?_, ?_⟩
    · intro r hr hh
      cases hb : r.body.eval flNext with
      | false => rfl
      | true =>
        match hGammaBotIff.mpr ⟨r, hr, hh, hb⟩ with
        | ⟨r', hr', hh', hb'⟩ =>
          have hf := hGbot r' hr' hh'
          rw [hf] at hb'; exact Bool.noConfusion hb'
    · intro f hfDn
      have hvfTrue : visFluent R actNext f = true := (visFluent_iff_mem_activeDesc R actNext f).mpr hfDn
      have ⟨hposG, hnoG⟩ := hGat f (hSubAmb f hfDn)
      constructor
      · cases (hGammaLitIff ⟨f, flNext f⟩).mp hposG with
        | inl habs => rw [hvfTrue] at habs; exact Bool.noConfusion habs.2.1
        | inr hS => exact hS
      · intro r hr hh
        cases hb : r.body.eval flNext with
        | false => rfl
        | true =>
          match (hGammaLitIff ⟨f, !(flNext f)⟩).mpr (Or.inr ⟨r, hr, hh, hb⟩) with
          | ⟨r', hr', hh', hb'⟩ =>
            have hf := hnoG r' hr' hh'
            rw [hf] at hb'; exact Bool.noConfusion hb'
  · intro ⟨hAbsFalse, hSbot, hSat⟩
    constructor
    · intro r hr hh
      cases hb : r.body.eval flNext with
      | false => rfl
      | true =>
        match hGammaBotIff.mp ⟨r, hr, hh, hb⟩ with
        | ⟨r', hr', hh', hb'⟩ =>
          have hf := hSbot r' hr' hh'
          rw [hf] at hb'; exact Bool.noConfusion hb'
    · intro f hfAmb
      cases hvf : visFluent R actNext f with
      | true =>
        have hfDn : f ∈ Dn.sig.allFluents := (visFluent_iff_mem_activeDesc R actNext f).mp hvf
        have ⟨hposS, hnoS⟩ := hSat f hfDn
        refine ⟨(hGammaLitIff ⟨f, flNext f⟩).mpr (Or.inr hposS), ?_⟩
        intro r hr hh
        cases hb : r.body.eval flNext with
        | false => rfl
        | true =>
          cases (hGammaLitIff ⟨f, !(flNext f)⟩).mp ⟨r, hr, hh, hb⟩ with
          | inl habs => rw [hvf] at habs; exact Bool.noConfusion habs.2.1
          | inr h2 =>
            match h2 with
            | ⟨r', hr', hh', hb'⟩ =>
              have hf := hnoS r' hr' hh'
              rw [hf] at hb'; exact Bool.noConfusion hb'
      | false =>
        have hfn : flNext f = false := hAbsFalse f hfAmb hvf
        have hfNotDn : f ∉ Dn.sig.allFluents := fun hmem => by
          have ht := (visFluent_iff_mem_activeDesc R actNext f).mpr hmem
          rw [hvf] at ht; exact Bool.noConfusion ht
        rw [hfn]
        refine ⟨(hGammaLitIff ⟨f, false⟩).mpr (Or.inl ⟨hfAmb, hvf, rfl⟩), ?_⟩
        intro r hr hh
        cases hb : r.body.eval flNext with
        | false => rfl
        | true =>
          cases (hGammaLitIff ⟨f, true⟩).mp ⟨r, hr, hh, hb⟩ with
          | inl habs => exact Bool.noConfusion habs.2.2
          | inr h2 =>
            match h2 with
            | ⟨r', hr', hh', _⟩ => exact False.elim (hfNotDn (hSingleHeads r' hr' ⟨f, true⟩ hh'))

/-- Complete Definition 6(a)-(g) causal explanation predicate `J ∈ CE(Gamma_h(R, C0, α))`. -/
def GammaIsCE (R : RATSystem) (c0 : RATConfig) (α : List Action) (J : GammaInterp) : Prop :=
  -- (a) Initial configuration at t = 0
  (∀ m, m ∈ R.modules → J.actAt 0 m = containsNat c0.active m) ∧
  AgreeOn (activeDesc R (decodeK R (J.actAt 0))).sig.allFluents (J.flAt 0) c0.state ∧
  isAdmissibleDesc (activeDesc R (decodeK R (J.actAt 0))) (J.flAt 0) ∧
  (∀ f, f ∈ ambientFluents R → visFluent R (J.actAt 0) f = false → J.flAt 0 f = false) ∧
  -- (b) Fixed action occurrences for 0 <= t < h
  (∀ (t : Nat) (_ht : t < α.length) (a : Action), J.occAt t a = decide (a = α[t])) ∧
  -- (c)-(g) Stepwise module transitions, visibility, executability, selectors, and fluent CE
  (∀ (t : Nat) (ht : t < α.length),
    let atAct := α[t]
    visAction R (J.actAt t) atAct = true ∧
    isBlockedDesc (activeDesc R (decodeK R (J.actAt t))) atAct (J.flAt t) = false ∧
    (match atAct with
     | Action.ord _ => True
     | Action.load m => m ∈ R.modules ∧ J.actAt t m = false
     | Action.unload m => m ∈ R.modules ∧ J.actAt t m = true) ∧
    (∀ m, m ∈ R.modules → J.actAt (t + 1) m = nextActBit (J.actAt t) atAct m) ∧
    J.selAt t ∈ combinedInit R (decodeK R (J.actAt t)) (decodeK R (J.actAt (t + 1))) (J.flAt t) ∧
    IsCE (ambientFluents R)
      (gammaStepFluentRules R (J.actAt t) (J.flAt t) atAct (J.actAt (t + 1)) (J.selAt t))
      (J.flAt (t + 1)))

/-- Canonical trace equivalence between a `RATConfig` sequence and decoded `GammaInterp`. -/
def DecodesTrace (R : RATSystem) (h : Nat) (J : GammaInterp) (cs : Nat → RATConfig) : Prop :=
  ∀ t, t ≤ h →
    SameElems (decodeK R (J.actAt t)) (cs t).active ∧
    AgreeOn (activeDesc R (decodeK R (J.actAt t))).sig.allFluents (J.flAt t) (cs t).state

/-- Stepwise `h`-step RAT execution predicate for a configuration trace `cs : Nat → RATConfig`
    where active modules stay canonical (`K_t = decodeK R (containsNat K_t)`). -/
def IsCanonicalRATTrace (R : RATSystem) (c0 : RATConfig) (α : List Action) (cs : Nat → RATConfig) : Prop :=
  (∀ m, m ∈ c0.active → m ∈ R.modules) ∧
  cs 0 = ⟨decodeK R (containsNat c0.active), c0.state⟩ ∧
  ratAdmissible R (cs 0) ∧
  (∀ (t : Nat) (ht : t < α.length),
    (match α[t] with | Action.ord _ => True | Action.load m => m ∈ R.modules | Action.unload m => m ∈ R.modules) ∧
    ratStep R (cs t) α[t] (cs (t + 1)))

private theorem decodeK_nextActBit_sameElems (R : RATSystem) (act : ModId → Bool) (a : Action)
    (hValidAct : match a with
      | Action.ord _ => True
      | Action.load m => m ∈ R.modules ∧ act m = false
      | Action.unload m => m ∈ R.modules ∧ act m = true) :
    SameElems (decodeK R (nextActBit act a)) (nextModules (decodeK R act) a) := by
  intro x
  unfold decodeK nextActBit nextModules
  cases a with
  | ord _ => exact Iff.rfl
  | load m =>
    have ⟨hmMod, hactM⟩ := hValidAct
    have hnotIn : containsNat (R.modules.filter act) m = false := by
      apply (containsNat_false_iff _ m).mpr
      intro hmem
      have ha := ((mem_filter_iff act R.modules m).mp hmem).2
      rw [hactM] at ha; exact Bool.noConfusion ha
    dsimp only
    rw [hnotIn]
    show x ∈ R.modules.filter (fun z => if decide (z = m) then true else act z) ↔
         x ∈ R.modules.filter act ++ [m]
    rw [mem_filter_iff, mem_append_iff, mem_filter_iff]
    constructor
    · intro ⟨hxMod, hbx⟩
      cases hdec : decide (x = m) with
      | true => rw [of_decide_eq_true hdec]; exact Or.inr (List.Mem.head [])
      | false =>
        rw [hdec] at hbx
        exact Or.inl ⟨hxMod, hbx⟩
    · intro h
      cases h with
      | inl h1 =>
        match h1 with
        | ⟨hxMod, hactX⟩ =>
          refine ⟨hxMod, ?_⟩
          cases decide (x = m) with
          | true => rfl
          | false => exact hactX
      | inr hxm =>
        have heq : x = m := by cases hxm with | head => rfl | tail _ hm => cases hm
        rw [heq, decide_eq_true rfl]
        exact ⟨hmMod, rfl⟩
  | unload m =>
    show x ∈ R.modules.filter (fun z => if decide (z = m) then false else act z) ↔
         x ∈ (R.modules.filter act).filter (fun z => !(decide (z = m)))
    rw [mem_filter_iff, mem_filter_iff, mem_filter_iff]
    constructor
    · intro ⟨hxMod, hbx⟩
      cases hdec : decide (x = m) with
      | true => rw [hdec] at hbx; exact Bool.noConfusion hbx
      | false => rw [hdec] at hbx; exact ⟨⟨hxMod, hbx⟩, rfl⟩
    · intro ⟨⟨hxMod, hactX⟩, hne⟩
      refine ⟨hxMod, ?_⟩
      cases hdec : decide (x = m) with
      | true => rw [hdec] at hne; exact Bool.noConfusion hne
      | false => exact hactX

/-- Helper: `IsCE` of `singleStepTheory` transfers across `SameElems K1 K2`. -/
private theorem singleStepTheory_sameElems_K (R : RATSystem) {K1 K2 K1' K2' : List ModId}
    (hK : SameElems K1 K2) (hK' : SameElems K1' K2') (s : Valuation) (a : Action) (Y : List Lit) :
    SameElems (singleStepTheory R K1 s a K1' Y) (singleStepTheory R K2 s a K2' Y) := by
  have ⟨hb1, _, hall1, _, _, hdy1, _⟩ := activeDesc_sameElems R hK
  have ⟨hb2, _, hall2, _, hst2, _, _⟩ := activeDesc_sameElems R hK'
  have htaEq : ∀ law : DynamicLaw, targetApplicable (activeDesc R K1') law = targetApplicable (activeDesc R K2') law := by
    intro law
    unfold targetApplicable listSubset
    have h1 : containsNat (activeDesc R K1').sig.basicFluents law.head.fluent =
              containsNat (activeDesc R K2').sig.basicFluents law.head.fluent := by
      cases hc : containsNat (activeDesc R K1').sig.basicFluents law.head.fluent with
      | true => exact ((containsNat_iff _ _).mpr ((hb2 _).mp ((containsNat_iff _ _).mp hc))).symm
      | false => exact ((containsNat_false_iff _ _).mpr fun hm => by
          have ht := (containsNat_iff _ _).mpr ((hb2 _).mpr hm); rw [hc] at ht; exact Bool.noConfusion ht).symm
    have h2 : checkAll (containsNat (activeDesc R K1').sig.allFluents) law.ifCond.fluents =
              checkAll (containsNat (activeDesc R K2').sig.allFluents) law.ifCond.fluents := by
      suffices ∀ fs, checkAll (containsNat (activeDesc R K1').sig.allFluents) fs =
                     checkAll (containsNat (activeDesc R K2').sig.allFluents) fs from this law.ifCond.fluents
      intro fs
      induction fs with
      | nil => rfl
      | cons hd tl ih =>
        have hhd : containsNat (activeDesc R K1').sig.allFluents hd =
                   containsNat (activeDesc R K2').sig.allFluents hd := by
          cases hc : containsNat (activeDesc R K1').sig.allFluents hd with
          | true => exact ((containsNat_iff _ _).mpr ((hall2 _).mp ((containsNat_iff _ _).mp hc))).symm
          | false => exact ((containsNat_false_iff _ _).mpr fun hm => by
              have ht := (containsNat_iff _ _).mpr ((hall2 _).mpr hm); rw [hc] at ht; exact Bool.noConfusion ht).symm
        show (containsNat _ hd && _) = (containsNat _ hd && _)
        rw [hhd, ih]
    rw [h1, h2]
  intro r
  unfold singleStepTheory; dsimp only
  rw [mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff]
  have hst : r ∈ staticRules (activeDesc R K1') ↔ r ∈ staticRules (activeDesc R K2') := by
    unfold staticRules; rw [mem_map_iff, mem_map_iff]
    exact ⟨fun ⟨l, hl, h⟩ => ⟨l, (hst2 l).mp hl, h⟩, fun ⟨l, hl, h⟩ => ⟨l, (hst2 l).mpr hl, h⟩⟩
  have hdy : r ∈ dynamicRulesRAT (activeDesc R K1) (activeDesc R K1') s a ↔
             r ∈ dynamicRulesRAT (activeDesc R K2) (activeDesc R K2') s a := by
    unfold dynamicRulesRAT; rw [mem_map_iff, mem_map_iff]
    constructor
    · intro ⟨l, hlf, hreq⟩
      have ⟨hl1, hf1⟩ := (mem_filter_iff _ _ l).mp hlf
      rw [htaEq l] at hf1
      exact ⟨l, (mem_filter_iff _ _ l).mpr ⟨(hdy1 l).mp hl1, hf1⟩, hreq⟩
    · intro ⟨l, hlf, hreq⟩
      have ⟨hl2, hf2⟩ := (mem_filter_iff _ _ l).mp hlf
      rw [← htaEq l] at hf2
      exact ⟨l, (mem_filter_iff _ _ l).mpr ⟨(hdy1 l).mpr hl2, hf2⟩, hreq⟩
  have hin : r ∈ inertiaRulesRAT (activeDesc R K1) (activeDesc R K1') s ↔
             r ∈ inertiaRulesRAT (activeDesc R K2) (activeDesc R K2') s := by
    unfold inertiaRulesRAT; rw [mem_map_iff, mem_map_iff]
    constructor
    · intro ⟨f, hff, hreq⟩
      have ⟨hf1, hfc⟩ := (mem_filter_iff _ _ f).mp hff
      exact ⟨f, (mem_filter_iff _ _ f).mpr ⟨(hb1 f).mp hf1, (containsNat_iff _ f).mpr ((hb2 f).mp ((containsNat_iff _ f).mp hfc))⟩, hreq⟩
    · intro ⟨f, hff, hreq⟩
      have ⟨hf2, hfc⟩ := (mem_filter_iff _ _ f).mp hff
      exact ⟨f, (mem_filter_iff _ _ f).mpr ⟨(hb1 f).mpr hf2, (containsNat_iff _ f).mpr ((hb2 f).mpr ((containsNat_iff _ f).mp hfc))⟩, hreq⟩
  rw [hst, hdy, hin]

private theorem filter_unique_elem (p : Nat → Bool) (m : Nat) :
    ∀ (xs : List Nat), NoDupFluents xs → m ∈ xs → p m = true →
      (∀ z, z ∈ xs → p z = true → z = m) →
      xs.filter p = [m]
  | [], _, hm, _, _ => by cases hm
  | hd :: tl, hnd, hm, hpm, honly => by
    have hndTl : NoDupFluents tl := fun i j hi hj hij =>
      hnd (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
    have hhdNotTl : hd ∉ tl := by
      intro hmem
      match (mem_iff_exists_getElem tl hd).mp hmem with
      | ⟨j, hj, hjeq⟩ => exact hnd 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _) hjeq.symm
    cases hm with
    | head =>
      unfold List.filter
      rw [hpm]
      suffices tl.filter p = [] by rw [this]
      have hallF : ∀ z, z ∈ tl → p z = false := fun z hz =>
        bool_eq_false_of_not_true fun hpt => hhdNotTl ((honly z (List.Mem.tail m hz) hpt) ▸ hz)
      clear hnd hndTl hhdNotTl hpm honly
      induction tl with
      | nil => rfl
      | cons a rest ih =>
        unfold List.filter; rw [hallF a (List.Mem.head rest)]
        exact ih (fun z hz => hallF z (List.Mem.tail a hz))
    | tail _ htl =>
      have hne : hd ≠ m := fun heq => hhdNotTl (heq ▸ htl)
      have hpf : p hd = false :=
        bool_eq_false_of_not_true fun hpt => hne (honly hd (List.Mem.head tl) hpt)
      unfold List.filter
      rw [hpf]
      exact filter_unique_elem p m tl hndTl htl hpm (fun z hz => honly z (List.Mem.tail hd hz))

private theorem newModules_decodeK_load (R : RATSystem) (hnd : NoDupFluents R.modules)
    (actT actNext : ModId → Bool) (m : ModId)
    (hmMod : m ∈ R.modules) (hactF : actT m = false)
    (hNextBit : ∀ x, x ∈ R.modules → actNext x = nextActBit actT (Action.load m) x) :
    newModules (decodeK R actT) (decodeK R actNext) = [m] := by
  have hFiltSub : ∀ (p q : Nat → Bool) (xs : List Nat),
      (xs.filter p).filter q = xs.filter (fun z => p z && q z) := by
    intro p q xs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      show (match p hd with | true => hd :: tl.filter p | false => tl.filter p).filter q =
           match p hd && q hd with | true => hd :: tl.filter (fun z => p z && q z) | false => tl.filter (fun z => p z && q z)
      cases p hd with
      | true =>
        dsimp only
        show (match q hd with | true => hd :: (tl.filter p).filter q | false => (tl.filter p).filter q) = _
        cases q hd with
        | true => exact congrArg (List.cons hd) ih
        | false => exact ih
      | false => exact ih
  unfold newModules decodeK
  rw [hFiltSub]
  apply filter_unique_elem (fun z => actNext z && !(containsNat (R.modules.filter actT) z)) m R.modules hnd hmMod
  · have hmT : actNext m = true := by
      rw [hNextBit m hmMod]; unfold nextActBit; dsimp only; rw [decide_eq_true rfl]; rfl
    have hmNot : containsNat (R.modules.filter actT) m = false :=
      (containsNat_false_iff _ m).mpr fun hm => by
        have ha := ((mem_filter_iff actT R.modules m).mp hm).2; rw [hactF] at ha; exact Bool.noConfusion ha
    rw [hmT, hmNot]; rfl
  · intro z hz htz
    have hzn : actNext z = true := bool_and_left htz
    have hzNot : containsNat (R.modules.filter actT) z = false := by
      have hnb := bool_and_right htz
      cases hc : containsNat (R.modules.filter actT) z with
      | false => rfl
      | true => rw [hc] at hnb; exact Bool.noConfusion hnb
    rw [hNextBit z hz] at hzn
    unfold nextActBit at hzn; dsimp only at hzn
    cases hdec : decide (z = m) with
    | true => exact of_decide_eq_true hdec
    | false =>
      rw [hdec] at hzn
      have hin : z ∈ R.modules.filter actT := (mem_filter_iff actT R.modules z).mpr ⟨hz, hzn⟩
      have hct := (containsNat_iff _ z).mpr hin
      rw [hzNot] at hct; exact Bool.noConfusion hct

private theorem newModules_decodeK_no_load (R : RATSystem)
    (actT actNext : ModId → Bool) (a : Action)
    (hNotLoad : ∀ m, a ≠ Action.load m)
    (hNextBit : ∀ x, x ∈ R.modules → actNext x = nextActBit actT a x) :
    newModules (decodeK R actT) (decodeK R actNext) = [] := by
  unfold newModules
  suffices ∀ (xs : List ModId), (∀ z, z ∈ xs → z ∈ decodeK R actT) →
      xs.filter (fun z => !(containsNat (decodeK R actT) z)) = [] from
    this (decodeK R actNext) (fun z hz => by
      have ⟨hzMod, hzNext⟩ := (mem_filter_iff actNext R.modules z).mp hz
      rw [hNextBit z hzMod] at hzNext
      cases a with
      | load m => exact False.elim (hNotLoad m rfl)
      | ord _ => exact (mem_filter_iff actT R.modules z).mpr ⟨hzMod, hzNext⟩
      | unload m =>
        unfold nextActBit at hzNext; dsimp only at hzNext
        cases hdec : decide (z = m) with
        | true => rw [hdec] at hzNext; exact Bool.noConfusion hzNext
        | false => rw [hdec] at hzNext; exact (mem_filter_iff actT R.modules z).mpr ⟨hzMod, hzNext⟩)
  intro xs hsub
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    unfold List.filter
    rw [(containsNat_iff _ hd).mpr (hsub hd (List.Mem.head tl))]
    exact ih (fun z hz => hsub z (List.Mem.tail hd hz))

/-- **T6 (Theorem 5 — Forward Direction: Decoded `CE(Gamma_h)` -> RAT Execution):**
    Every causally explained interpretation `J ∈ CE(Gamma_h(R, C0, α))` decodes to a valid
    `h`-step RAT execution `C_0 →_RAT^{a_0} C_1 ⋯ →_RAT^{a_{h-1}} C_h`. -/
theorem thm5_gamma_ce_implies_rat_execution (R : RATSystem) (hValid : ValidRATSystem R)
    (c0 : RATConfig) (α : List Action) (J : GammaInterp)
    (hGamma : GammaIsCE R c0 α J) :
    ratAdmissible R (decodeConfig R J 0) ∧
    ∀ (t : Nat) (ht : t < α.length),
      ratStep R (decodeConfig R J t) α[t] ⟨nextModules (decodeK R (J.actAt t)) α[t], J.flAt (t + 1)⟩ := by
  have ⟨_, _, hAdm0, _, _, hSteps⟩ := hGamma
  have hSelVis : ∀ (k : Nat) (hk : k < α.length),
      ∀ l, l ∈ J.selAt k → l.fluent ∈ (activeDesc R (decodeK R (J.actAt (k + 1)))).sig.basicFluents := by
    intro k hk
    have ⟨_, _, hActV, hNextBit, hSelMem, _⟩ := hSteps k hk
    have hKtSub : ∀ m, m ∈ decodeK R (J.actAt k) → m ∈ R.modules := fun m hm => ((mem_filter_iff _ _ m).mp hm).1
    cases ha : α[k] with
    | ord _ =>
      rw [ha] at hNextBit
      have hEmp := newModules_decodeK_no_load R (J.actAt k) (J.actAt (k + 1)) (Action.ord _) (fun _ h => Action.noConfusion h) hNextBit
      unfold combinedInit at hSelMem; rw [hEmp] at hSelMem; dsimp only [List.foldl] at hSelMem
      have hYnil : J.selAt k = [] := by
        generalize hy : J.selAt k = y at hSelMem
        cases hSelMem with | head => rfl | tail _ hm => cases hm
      intro l hl; rw [hYnil] at hl; cases hl
    | unload _ =>
      rw [ha] at hNextBit
      have hEmp := newModules_decodeK_no_load R (J.actAt k) (J.actAt (k + 1)) (Action.unload _) (fun _ h => Action.noConfusion h) hNextBit
      unfold combinedInit at hSelMem; rw [hEmp] at hSelMem; dsimp only [List.foldl] at hSelMem
      have hYnil : J.selAt k = [] := by
        generalize hy : J.selAt k = y at hSelMem
        cases hSelMem with | head => rfl | tail _ hm => cases hm
      intro l hl; rw [hYnil] at hl; cases hl
    | load m =>
      rw [ha] at hActV hNextBit
      have hNewM := newModules_decodeK_load R hValid.1 (J.actAt k) (J.actAt (k + 1)) m hActV.1 hActV.2 hNextBit
      unfold combinedInit at hSelMem; rw [hNewM] at hSelMem
      have hSelIn : J.selAt k ∈ (R.modOf m).initFn (J.flAt k) := by
        have h1 : cartAppend [[]] ((R.modOf m).initFn (J.flAt k)) = (R.modOf m).initFn (J.flAt k) := by
          unfold cartAppend; dsimp only [cartAppend]
          have hma : ∀ xs : List (List Lit), xs.map (fun y => [] ++ y) = xs := by
            intro xs; induction xs with | nil => rfl | cons h t ih => exact congrArg (List.cons h) ih
          rw [hma, List.append_nil]
        exact h1 ▸ hSelMem
      have hmNotKt : m ∉ decodeK R (J.actAt k) := fun hm => by
        have ha' := ((mem_filter_iff _ _ m).mp hm).2; rw [hActV.2] at ha'; exact Bool.noConfusion ha'
      have hmInKn : m ∈ decodeK R (J.actAt (k + 1)) :=
        (mem_filter_iff _ R.modules m).mpr ⟨hActV.1, by rw [hNextBit m hActV.1]; unfold nextActBit; dsimp only; rw [decide_eq_true rfl]; rfl⟩
      intro l hl
      exact (activeDesc_basic_mem R _ l.fluent).mpr
        (Or.inr ⟨m, hmInKn, (hValid.2.2.2.2 _ m hKtSub hActV.1 hmNotKt).2 (J.flAt k) (J.selAt k) hSelIn l hl⟩)
  have hStepAdm : ∀ (t : Nat), t ≤ α.length → ratAdmissible R (decodeConfig R J t) := by
    intro t
    induction t with
    | zero => intro _; exact hAdm0
    | succ k _ =>
      intro hkle
      have hk : k < α.length := Nat.lt_of_succ_le hkle
      have ⟨_, _, _, _, _, hGCE⟩ := hSteps k hk
      have hKnSub : ∀ m, m ∈ decodeK R (J.actAt (k + 1)) → m ∈ R.modules :=
        fun m hm => ((mem_filter_iff _ R.modules m).mp hm).1
      have ⟨_, hSCE⟩ := (gammaStepFluentRules_iff_singleStep R hValid (J.actAt k) (J.actAt (k + 1))
        (J.flAt k) (J.flAt (k + 1)) α[k] (J.selAt k) (hSelVis k hk)).mp hGCE
      exact admissible_of_singleStep_IsCE R (decodeK R (J.actAt k)) (decodeK R (J.actAt (k + 1)))
        (J.flAt k) (J.flAt (k + 1)) α[k] (J.selAt k) (hValid.2.2.2.1 _ hKnSub).1 (hSelVis k hk) hSCE
  refine ⟨hAdm0, ?_⟩
  intro t ht
  have ⟨hVisA, hNotBlk, hActV, hNextBit, hSelMem, hGCE⟩ := hSteps t ht
  have hAdmT := hStepAdm t (Nat.le_of_lt ht)
  have hAdmN := hStepAdm (t + 1) ht
  have hSameNext : SameElems (decodeK R (J.actAt (t + 1))) (nextModules (decodeK R (J.actAt t)) α[t]) := by
    intro x
    have h1 : x ∈ decodeK R (J.actAt (t + 1)) ↔ x ∈ decodeK R (nextActBit (J.actAt t) α[t]) := by
      unfold decodeK; rw [mem_filter_iff, mem_filter_iff]
      exact ⟨fun ⟨hm, ha⟩ => ⟨hm, (hNextBit x hm) ▸ ha⟩, fun ⟨hm, ha⟩ => ⟨hm, (hNextBit x hm).symm ▸ ha⟩⟩
    exact Iff.trans h1 (decodeK_nextActBit_sameElems R (J.actAt t) α[t] hActV x)
  have hEnaT : isEnabledRAT R (decodeK R (J.actAt t)) α[t] (J.flAt t) = true := by
    unfold isEnabledRAT isEnabledDesc
    rw [(containsAct_iff _ _).mpr ((visAction_iff_mem_activeDesc R (J.actAt t) α[t]).mp hVisA), hNotBlk]
    cases ha : α[t] with
    | ord _ => rfl
    | load m =>
      rw [ha] at hActV
      have hnot : containsNat (decodeK R (J.actAt t)) m = false :=
        (containsNat_false_iff _ m).mpr fun hm => by
          have ha' := ((mem_filter_iff _ _ m).mp hm).2; rw [hActV.2] at ha'; exact Bool.noConfusion ha'
      dsimp only; rw [hnot]; rfl
    | unload m =>
      rw [ha] at hActV
      have hin : containsNat (decodeK R (J.actAt t)) m = true :=
        (containsNat_iff _ m).mpr ((mem_filter_iff _ _ m).mpr hActV)
      dsimp only; rw [hin]; rfl
  have ⟨_, hSCE⟩ := (gammaStepFluentRules_iff_singleStep R hValid (J.actAt t) (J.actAt (t + 1))
    (J.flAt t) (J.flAt (t + 1)) α[t] (J.selAt t) (hSelVis t ht)).mp hGCE
  have ⟨hbS, _, hallS, _, hstS, _, _⟩ := activeDesc_sameElems R hSameNext
  have hAdmNext : isAdmissibleDesc (activeDesc R (nextModules (decodeK R (J.actAt t)) α[t])) (J.flAt (t + 1)) := by
    refine ⟨agreeOn_refl _ _, ?_⟩
    have hSR : SameElems (stateTheoryDesc (activeDesc R (decodeK R (J.actAt (t + 1)))) (J.flAt (t + 1)))
                         (stateTheoryDesc (activeDesc R (nextModules (decodeK R (J.actAt t)) α[t])) (J.flAt (t + 1))) := by
      intro r
      unfold stateTheoryDesc basicFactRules staticRules
      rw [mem_append_iff, mem_append_iff, mem_map_iff, mem_map_iff, mem_map_iff, mem_map_iff]
      constructor
      · intro h
        cases h with
        | inl h1 => match h1 with | ⟨f, hf, hq⟩ => exact Or.inl ⟨f, (hbS f).mp hf, hq⟩
        | inr h1 => match h1 with | ⟨l, hl, hq⟩ => exact Or.inr ⟨l, (hstS l).mp hl, hq⟩
      · intro h
        cases h with
        | inl h1 => match h1 with | ⟨f, hf, hq⟩ => exact Or.inl ⟨f, (hbS f).mpr hf, hq⟩
        | inr h1 => match h1 with | ⟨l, hl, hq⟩ => exact Or.inr ⟨l, (hstS l).mpr hl, hq⟩
    exact (IsCE_congr_rules hallS hSR).mp hAdmN.2
  have hCEStepNext : IsCE (activeDesc R (nextModules (decodeK R (J.actAt t)) α[t])).sig.allFluents
      (singleStepTheory R (decodeK R (J.actAt t)) (J.flAt t) α[t] (nextModules (decodeK R (J.actAt t)) α[t]) (J.selAt t))
      (J.flAt (t + 1)) :=
    (IsCE_congr_rules hallS (singleStepTheory_sameElems_K R (fun _ => Iff.rfl) hSameNext (J.flAt t) α[t] (J.selAt t))).mp hSCE
  have hSelMemNext : J.selAt t ∈ combinedInit R (decodeK R (J.actAt t))
      (nextModules (decodeK R (J.actAt t)) α[t]) (J.flAt t) := by
    cases ha : α[t] with
    | ord _ =>
      rw [ha] at hNextBit
      have hEmp := newModules_decodeK_no_load R (J.actAt t) (J.actAt (t + 1)) (Action.ord _) (fun _ h => Action.noConfusion h) hNextBit
      unfold combinedInit at hSelMem; rw [hEmp] at hSelMem
      show J.selAt t ∈ combinedInit R (decodeK R (J.actAt t)) (decodeK R (J.actAt t)) (J.flAt t)
      rw [combinedInit_self]; exact hSelMem
    | unload m =>
      rw [ha] at hNextBit
      have hEmp1 := newModules_decodeK_no_load R (J.actAt t) (J.actAt (t + 1)) (Action.unload m) (fun _ h => Action.noConfusion h) hNextBit
      have hEmp2 : newModules (decodeK R (J.actAt t)) (nextModules (decodeK R (J.actAt t)) (Action.unload m)) = [] := by
        unfold newModules nextModules; dsimp only
        suffices ∀ (xs : List ModId), (∀ z, z ∈ xs → z ∈ decodeK R (J.actAt t)) →
            xs.filter (fun z => !(containsNat (decodeK R (J.actAt t)) z)) = [] from
          this _ (fun z hz => ((mem_filter_iff _ _ z).mp hz).1)
        intro xs hsub
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
          unfold List.filter; rw [(containsNat_iff _ hd).mpr (hsub hd (List.Mem.head tl))]
          exact ih (fun z hz => hsub z (List.Mem.tail hd hz))
      unfold combinedInit at hSelMem ⊢
      rw [hEmp1] at hSelMem; rw [hEmp2]; exact hSelMem
    | load m =>
      rw [ha] at hActV hNextBit
      have hmNotKt : m ∉ decodeK R (J.actAt t) := fun hm => by
        have ha' := ((mem_filter_iff _ _ m).mp hm).2; rw [hActV.2] at ha'; exact Bool.noConfusion ha'
      have hNextM : nextModules (decodeK R (J.actAt t)) (Action.load m) = decodeK R (J.actAt t) ++ [m] := by
        unfold nextModules; dsimp only; rw [(containsNat_false_iff _ m).mpr hmNotKt]; rfl
      have hNewM := newModules_decodeK_load R hValid.1 (J.actAt t) (J.actAt (t + 1)) m hActV.1 hActV.2 hNextBit
      rw [hNextM, combinedInit_load R _ m hmNotKt]
      unfold combinedInit at hSelMem; rw [hNewM] at hSelMem
      have h1 : cartAppend [[]] ((R.modOf m).initFn (J.flAt t)) = (R.modOf m).initFn (J.flAt t) := by
        unfold cartAppend; dsimp only [cartAppend]
        have hma : ∀ xs : List (List Lit), xs.map (fun y => [] ++ y) = xs := by
          intro xs; induction xs with | nil => rfl | cons h t ih => exact congrArg (List.cons h) ih
        rw [hma, List.append_nil]
      exact h1 ▸ hSelMem
  exact ⟨hAdmT, hAdmNext, hEnaT, rfl, J.selAt t, hSelMemNext, hCEStepNext⟩

/-- Pure constructive list lookup (zero `Classical.choice`). -/
def nthActOpt : List Action → Nat → Option Action
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: tl, n + 1 => nthActOpt tl n

theorem nthActOpt_eq_getElem : ∀ (α : List Action) (t : Nat) (ht : t < α.length),
    nthActOpt α t = some α[t]
  | [], _, ht => False.elim (Nat.not_lt_zero _ ht)
  | _ :: _, 0, _ => rfl
  | _ :: tl, n + 1, ht => nthActOpt_eq_getElem tl n (Nat.lt_of_succ_lt_succ ht)

/-- Helper: build the canonical `GammaInterp` encoding a given `h`-step RAT execution with
    chosen initializer assignments `sel : Nat → List Lit` (Section 6.2 Proof sketch (iii)). -/
def encodeTraceToGamma (R : RATSystem) (α : List Action) (cs : Nat → RATConfig)
    (sel : Nat → List Lit) : GammaInterp :=
  { actAt := fun t m => containsNat (cs t).active m
    flAt := fun t f => if visFluent R (fun m => containsNat (cs t).active m) f then (cs t).state f else false
    occAt := fun t a => match nthActOpt α t with | some atAct => decide (a = atAct) | none => false
    selAt := sel }

/-- **T6 (Theorem 5 — Reverse Direction: RAT Execution -> `CE(Gamma_h)`):**
    Every valid `h`-step RAT execution `cs` with witnessed initializer choices `sel` encodes
    directly into a causally explained interpretation `J ∈ CE(Gamma_h(R, C0, α))` decoding back to `cs`. -/
theorem thm5_rat_execution_implies_gamma_ce (R : RATSystem) (hValid : ValidRATSystem R)
    (c0 : RATConfig) (α : List Action) (cs : Nat → RATConfig) (sel : Nat → List Lit)
    (hSub0 : ∀ m, m ∈ c0.active → m ∈ R.modules)
    (hC0 : cs 0 = c0)
    (hAdm0 : ratAdmissible R c0)
    (hSteps : ∀ (t : Nat) (ht : t < α.length),
      (match α[t] with | Action.ord _ => True | Action.load m => m ∈ R.modules | Action.unload m => m ∈ R.modules) ∧
      ratAdmissible R (cs t) ∧
      ratAdmissible R (cs (t + 1)) ∧
      isEnabledRAT R (cs t).active α[t] (cs t).state = true ∧
      (cs (t + 1)).active = nextModules (cs t).active α[t] ∧
      sel t ∈ combinedInit R (cs t).active (cs (t + 1)).active (cs t).state ∧
      IsCE (activeDesc R (cs (t + 1)).active).sig.allFluents
        (singleStepTheory R (cs t).active (cs t).state α[t] (cs (t + 1)).active (sel t))
        (cs (t + 1)).state) :
    let J := encodeTraceToGamma R α cs sel
    GammaIsCE R c0 α J ∧ DecodesTrace R α.length J cs := by
  let J := encodeTraceToGamma R α cs sel
  have hSubAll : ∀ t, t ≤ α.length → ∀ m, m ∈ (cs t).active → m ∈ R.modules := by
    intro t
    induction t with
    | zero => intro _ m hm; rw [hC0] at hm; exact hSub0 m hm
    | succ k ih =>
      intro hkle m hm
      have hk : k < α.length := Nat.lt_of_succ_le hkle
      have ⟨hActMod, _, _, _, hNext, _, _⟩ := hSteps k hk
      rw [hNext] at hm
      cases ha : α[k] with
      | ord _ => rw [ha] at hm; exact ih (Nat.le_of_lt hk) m hm
      | unload m' =>
        rw [ha] at hm
        exact ih (Nat.le_of_lt hk) m ((mem_filter_iff _ _ m).mp hm).1
      | load m' =>
        rw [ha] at hm hActMod
        unfold nextModules at hm; dsimp only at hm
        cases hc : containsNat (cs k).active m' with
        | true => rw [hc] at hm; exact ih (Nat.le_of_lt hk) m hm
        | false =>
          rw [hc] at hm
          cases (mem_append_iff _ [m'] m).mp hm with
          | inl h1 => exact ih (Nat.le_of_lt hk) m h1
          | inr h2 =>
            have heq : m = m' := by cases h2 with | head => rfl | tail _ h3 => cases h3
            exact heq ▸ hActMod
  have hSameK : ∀ t, t ≤ α.length → SameElems (decodeK R (J.actAt t)) (cs t).active := by
    intro t htle m
    unfold J encodeTraceToGamma decodeK
    dsimp only
    rw [mem_filter_iff, containsNat_iff]
    exact ⟨fun h => h.2, fun hm => ⟨hSubAll t htle m hm, hm⟩⟩
  have hAgFl : ∀ t, t ≤ α.length →
      AgreeOn (activeDesc R (decodeK R (J.actAt t))).sig.allFluents (J.flAt t) (cs t).state := by
    intro t _ f hf
    have hvf : visFluent R (J.actAt t) f = true := (visFluent_iff_mem_activeDesc R _ f).mpr hf
    unfold J encodeTraceToGamma at hvf ⊢; dsimp only at hvf ⊢
    rw [hvf]; rfl
  have hAbsFl : ∀ t f, f ∈ ambientFluents R → visFluent R (J.actAt t) f = false → J.flAt t f = false := by
    intro t f _ hvf
    unfold J encodeTraceToGamma at hvf ⊢; dsimp only at hvf ⊢
    rw [hvf]; rfl
  have hDec : DecodesTrace R α.length J cs := fun t htle => ⟨hSameK t htle, hAgFl t htle⟩
  have hAdmJ0 : isAdmissibleDesc (activeDesc R (decodeK R (J.actAt 0))) (J.flAt 0) := by
    have hS0 := hSameK 0 (Nat.zero_le _)
    rw [hC0] at hS0
    have ⟨hb0, _, hall0, _, hst0, _, _⟩ := activeDesc_sameElems R hS0
    have hag0 : AgreeOn (activeDesc R (decodeK R (J.actAt 0))).sig.allFluents (J.flAt 0) c0.state := by
      rw [← hC0]; exact hAgFl 0 (Nat.zero_le _)
    have hWF0 : WellFormedDesc (activeDesc R (decodeK R (J.actAt 0))) :=
      hValid.2.2.2.1 _ (fun m hm => ((mem_filter_iff _ _ m).mp hm).1)
    have hBF0 : basicFactRules (activeDesc R (decodeK R (J.actAt 0))).sig.basicFluents (J.flAt 0) =
                basicFactRules (activeDesc R (decodeK R (J.actAt 0))).sig.basicFluents c0.state := by
      unfold basicFactRules
      suffices ∀ (bs : List Fluent), (∀ f, f ∈ bs → f ∈ (activeDesc R (decodeK R (J.actAt 0))).sig.allFluents) →
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, J.flAt 0 f⟩) Formula.top) =
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, c0.state f⟩) Formula.top) from
        this _ (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf))
      intro bs hsub
      induction bs with
      | nil => rfl
      | cons hd tl ih =>
        show CausalRule.mk (Head.lit ⟨hd, J.flAt 0 hd⟩) Formula.top :: _ =
             CausalRule.mk (Head.lit ⟨hd, c0.state hd⟩) Formula.top :: _
        rw [hag0 hd (hsub hd (List.Mem.head tl)), ih (fun f hf => hsub f (List.Mem.tail hd hf))]
    have hBod0 : TheoryBodiesIn (activeDesc R (decodeK R (J.actAt 0))).sig.allFluents
        (stateTheoryDesc (activeDesc R (decodeK R (J.actAt 0))) c0.state) :=
      theoryBodies_append
        (basicFactRules_heads_bodies _ _ (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) c0.state).2
        (wf_heads_in_all _ hWF0).2
    have hSR0 : SameElems (stateTheoryDesc (activeDesc R (decodeK R (J.actAt 0))) c0.state)
                          (stateTheoryDesc (activeDesc R c0.active) c0.state) := by
      intro r
      unfold stateTheoryDesc basicFactRules staticRules
      rw [mem_append_iff, mem_append_iff, mem_map_iff, mem_map_iff, mem_map_iff, mem_map_iff]
      constructor
      · intro h
        cases h with
        | inl h1 => match h1 with | ⟨f, hf, hq⟩ => exact Or.inl ⟨f, (hb0 f).mp hf, hq⟩
        | inr h1 => match h1 with | ⟨l, hl, hq⟩ => exact Or.inr ⟨l, (hst0 l).mp hl, hq⟩
      · intro h
        cases h with
        | inl h1 => match h1 with | ⟨f, hf, hq⟩ => exact Or.inl ⟨f, (hb0 f).mpr hf, hq⟩
        | inr h1 => match h1 with | ⟨l, hl, hq⟩ => exact Or.inr ⟨l, (hst0 l).mpr hl, hq⟩
    refine ⟨agreeOn_refl _ _, ?_⟩
    unfold stateTheoryDesc; rw [hBF0]
    exact (IsCE_congr_val hBod0 (agreeOn_symm hag0)).mp ((IsCE_congr_rules hall0 hSR0).mpr hAdm0.2)
  refine ⟨⟨?_, ?_, hAdmJ0, hAbsFl 0, ?_, ?_⟩, hDec⟩
  · intro m _; unfold encodeTraceToGamma; dsimp only; rw [hC0]
  · rw [← hC0]; exact hAgFl 0 (Nat.zero_le _)
  · intro t ht a
    unfold encodeTraceToGamma; dsimp only
    rw [nthActOpt_eq_getElem α t ht]
  · intro t ht
    have ⟨hActMod, _, _, hEna, hNext, hSelMem, hCE⟩ := hSteps t ht
    have hSt := hSameK t (Nat.le_of_lt ht)
    have hSn := hSameK (t + 1) ht
    have hAgt := hAgFl t (Nat.le_of_lt ht)
    have hAgn := hAgFl (t + 1) ht
    have ⟨hbt, _, hallt, hactt, _, _, hnxt⟩ := activeDesc_sameElems R hSt
    have ⟨hbn, _, halln, _, _, _, _⟩ := activeDesc_sameElems R hSn
    have hEnaDesc := bool_and_left hEna
    have hInAct : α[t] ∈ (activeDesc R (cs t).active).sig.actions := (containsAct_iff _ _).mp (bool_and_left hEnaDesc)
    have hVisA : visAction R (J.actAt t) α[t] = true :=
      (visAction_iff_mem_activeDesc R (J.actAt t) α[t]).mpr ((hactt α[t]).mpr hInAct)
    have hNotBlk : isBlockedDesc (activeDesc R (decodeK R (J.actAt t))) α[t] (J.flAt t) = false := by
      have hnb := bool_and_right hEnaDesc
      have hblkF : isBlockedDesc (activeDesc R (cs t).active) α[t] (cs t).state = false := by
        cases hb : isBlockedDesc (activeDesc R (cs t).active) α[t] (cs t).state with
        | false => rfl
        | true => rw [hb] at hnb; exact Bool.noConfusion hnb
      have hWFt : WellFormedDesc (activeDesc R (decodeK R (J.actAt t))) :=
        hValid.2.2.2.1 _ (fun m hm => ((mem_filter_iff _ _ m).mp hm).1)
      apply (any_eq_false_iff _ _).mpr
      intro r hr
      have hrCs : r ∈ (activeDesc R (cs t).active).nonExecLaws := (hnxt r).mp hr
      have hfs := (any_eq_false_iff _ _).mp hblkF r hrCs
      rw [Formula.eval_congr_on_fluents r.cond (J.flAt t) (cs t).state (fun f hf => hAgt f ((hWFt.2.2.2 r hr).2 f hf))]
      exact hfs
    have hActV : match α[t] with
        | Action.ord _ => True
        | Action.load m => m ∈ R.modules ∧ J.actAt t m = false
        | Action.unload m => m ∈ R.modules ∧ J.actAt t m = true := by
      have hmodSt := bool_and_right hEna
      cases ha : α[t] with
      | ord _ => trivial
      | load m =>
        rw [ha] at hActMod hmodSt
        dsimp only at hmodSt
        refine ⟨hActMod, ?_⟩
        unfold J encodeTraceToGamma; dsimp only
        cases hc : containsNat (cs t).active m with
        | false => rfl
        | true => rw [hc] at hmodSt; exact Bool.noConfusion hmodSt
      | unload m =>
        rw [ha] at hActMod hmodSt
        exact ⟨hActMod, hmodSt⟩
    have hNextBit : ∀ m, m ∈ R.modules → J.actAt (t + 1) m = nextActBit (J.actAt t) α[t] m := by
      intro m _
      unfold J encodeTraceToGamma nextActBit; dsimp only
      rw [hNext]
      cases ha : α[t] with
      | ord _ => rfl
      | load m' =>
        unfold nextModules; dsimp only
        cases hc : containsNat (cs t).active m' with
        | true =>
          cases hdec : decide (m = m') with
          | true => rw [of_decide_eq_true hdec]; exact hc
          | false => rfl
        | false =>
          cases hdec : decide (m = m') with
          | true =>
            rw [of_decide_eq_true hdec]
            exact (containsNat_iff _ m').mpr ((mem_append_iff _ [m'] m').mpr (Or.inr (List.Mem.head [])))
          | false =>
            have hne : m ≠ m' := fun h => by rw [decide_eq_true h] at hdec; exact Bool.noConfusion hdec
            cases hm : containsNat (cs t).active m with
            | true => exact (containsNat_iff _ m).mpr ((mem_append_iff _ [m'] m).mpr (Or.inl ((containsNat_iff _ m).mp hm)))
            | false =>
              exact (containsNat_false_iff _ m).mpr fun hmem => by
                cases (mem_append_iff _ [m'] m).mp hmem with
                | inl h1 => rw [(containsNat_iff _ m).mpr h1] at hm; exact Bool.noConfusion hm
                | inr h2 => cases h2 with | head => exact hne rfl | tail _ h3 => cases h3
      | unload m' =>
        unfold nextModules; dsimp only
        cases hdec : decide (m = m') with
        | true =>
          rw [of_decide_eq_true hdec]
          exact (containsNat_false_iff _ m').mpr fun hmem => by
            have hne := ((mem_filter_iff _ _ m').mp hmem).2
            rw [decide_eq_true rfl] at hne; exact Bool.noConfusion hne
        | false =>
          cases hm : containsNat (cs t).active m with
          | true =>
            exact (containsNat_iff _ m).mpr ((mem_filter_iff _ _ m).mpr ⟨(containsNat_iff _ m).mp hm, by rw [hdec]; rfl⟩)
          | false =>
            exact (containsNat_false_iff _ m).mpr fun hmem => by
              have h1 := ((mem_filter_iff _ _ m).mp hmem).1
              rw [(containsNat_iff _ m).mpr h1] at hm; exact Bool.noConfusion hm
    -- Match initializer selection under `SameElems`
    have hSelJ : J.selAt t ∈ combinedInit R (decodeK R (J.actAt t)) (decodeK R (J.actAt (t + 1))) (J.flAt t) := by
      have hKtSub : ∀ m, m ∈ decodeK R (J.actAt t) → m ∈ R.modules := fun m hm => ((mem_filter_iff _ _ m).mp hm).1
      cases ha : α[t] with
      | ord _ =>
        rw [ha] at hNext hNextBit
        have hEmp := newModules_decodeK_no_load R (J.actAt t) (J.actAt (t + 1)) (Action.ord _) (fun _ h => Action.noConfusion h) hNextBit
        rw [hNext] at hSelMem; dsimp only [nextModules] at hSelMem; rw [combinedInit_self] at hSelMem
        unfold combinedInit; rw [hEmp]; exact hSelMem
      | unload m =>
        rw [ha] at hNext hNextBit
        have hEmp1 : newModules (cs t).active (cs (t + 1)).active = [] := by
          rw [hNext]; unfold newModules nextModules; dsimp only
          suffices ∀ (xs : List ModId), (∀ z, z ∈ xs → z ∈ (cs t).active) →
              xs.filter (fun z => !(containsNat (cs t).active z)) = [] from
            this _ (fun z hz => ((mem_filter_iff _ _ z).mp hz).1)
          intro xs hsub
          induction xs with
          | nil => rfl
          | cons hd tl ih =>
            unfold List.filter; rw [(containsNat_iff _ hd).mpr (hsub hd (List.Mem.head tl))]
            exact ih (fun z hz => hsub z (List.Mem.tail hd hz))
        have hEmp2 := newModules_decodeK_no_load R (J.actAt t) (J.actAt (t + 1)) (Action.unload m) (fun _ h => Action.noConfusion h) hNextBit
        unfold combinedInit at hSelMem ⊢
        rw [hEmp1] at hSelMem; rw [hEmp2]; exact hSelMem
      | load m =>
        rw [ha] at hNext hActV hNextBit
        have hmNotCs : m ∉ (cs t).active := fun hm => by
          have hc := (containsNat_iff _ m).mpr hm
          have hmf : J.actAt t m = false := hActV.2
          unfold J encodeTraceToGamma at hmf; dsimp only at hmf
          rw [hc] at hmf; exact Bool.noConfusion hmf
        have hmNotKt : m ∉ decodeK R (J.actAt t) := fun hm => hmNotCs ((hSt m).mp hm)
        have hNextCs : (cs (t + 1)).active = (cs t).active ++ [m] := by
          rw [hNext]; unfold nextModules; dsimp only; rw [(containsNat_false_iff _ m).mpr hmNotCs]; rfl
        rw [hNextCs, combinedInit_load R _ m hmNotCs] at hSelMem
        have hNewM := newModules_decodeK_load R hValid.1 (J.actAt t) (J.actAt (t + 1)) m hActV.1 hActV.2 hNextBit
        unfold combinedInit; rw [hNewM]
        have h1 : cartAppend [[]] ((R.modOf m).initFn (J.flAt t)) = (R.modOf m).initFn (J.flAt t) := by
          unfold cartAppend; dsimp only [cartAppend]
          have hma : ∀ xs : List (List Lit), xs.map (fun y => [] ++ y) = xs := by
            intro xs; induction xs with | nil => rfl | cons h tl ih => exact congrArg (List.cons h) ih
          rw [hma, List.append_nil]
        show sel t ∈ cartAppend [[]] ((R.modOf m).initFn (J.flAt t))
        rw [h1, (hValid.2.2.2.2 _ m hKtSub hActV.1 hmNotKt).1 (J.flAt t) (cs t).state hAgt]
        exact hSelMem
    have hSelVisJ : ∀ l, l ∈ J.selAt t →
        l.fluent ∈ (activeDesc R (decodeK R (J.actAt (t + 1)))).sig.basicFluents := by
      have hKtSub : ∀ m, m ∈ decodeK R (J.actAt t) → m ∈ R.modules := fun m hm => ((mem_filter_iff _ _ m).mp hm).1
      cases ha : α[t] with
      | ord _ =>
        rw [ha] at hNextBit
        have hEmp := newModules_decodeK_no_load R (J.actAt t) (J.actAt (t + 1)) (Action.ord _) (fun _ h => Action.noConfusion h) hNextBit
        unfold combinedInit at hSelJ; rw [hEmp] at hSelJ; dsimp only [List.foldl] at hSelJ
        have hYnil : J.selAt t = [] := by
          generalize hy : J.selAt t = y at hSelJ
          cases hSelJ with | head => rfl | tail _ hm => cases hm
        intro l hl; rw [hYnil] at hl; cases hl
      | unload _ =>
        rw [ha] at hNextBit
        have hEmp := newModules_decodeK_no_load R (J.actAt t) (J.actAt (t + 1)) (Action.unload _) (fun _ h => Action.noConfusion h) hNextBit
        unfold combinedInit at hSelJ; rw [hEmp] at hSelJ; dsimp only [List.foldl] at hSelJ
        have hYnil : J.selAt t = [] := by
          generalize hy : J.selAt t = y at hSelJ
          cases hSelJ with | head => rfl | tail _ hm => cases hm
        intro l hl; rw [hYnil] at hl; cases hl
      | load m =>
        rw [ha] at hActV hNextBit
        have hNewM := newModules_decodeK_load R hValid.1 (J.actAt t) (J.actAt (t + 1)) m hActV.1 hActV.2 hNextBit
        unfold combinedInit at hSelJ; rw [hNewM] at hSelJ
        have h1 : cartAppend [[]] ((R.modOf m).initFn (J.flAt t)) = (R.modOf m).initFn (J.flAt t) := by
          unfold cartAppend; dsimp only [cartAppend]
          have hma : ∀ xs : List (List Lit), xs.map (fun y => [] ++ y) = xs := by
            intro xs; induction xs with | nil => rfl | cons h tl ih => exact congrArg (List.cons h) ih
          rw [hma, List.append_nil]
        have hSelIn : J.selAt t ∈ (R.modOf m).initFn (J.flAt t) := h1 ▸ hSelJ
        have hmNotKt : m ∉ decodeK R (J.actAt t) := fun hm => by
          have ha' := ((mem_filter_iff _ _ m).mp hm).2; rw [hActV.2] at ha'; exact Bool.noConfusion ha'
        have hmInKn : m ∈ decodeK R (J.actAt (t + 1)) :=
          (mem_filter_iff _ R.modules m).mpr ⟨hActV.1, by rw [hNextBit m hActV.1]; unfold nextActBit; dsimp only; rw [decide_eq_true rfl]; rfl⟩
        intro l hl
        exact (activeDesc_basic_mem R _ l.fluent).mpr
          (Or.inr ⟨m, hmInKn, (hValid.2.2.2.2 _ m hKtSub hActV.1 hmNotKt).2 (J.flAt t) (J.selAt t) hSelIn l hl⟩)
    -- Step theory on `J.flAt t` equals step theory on `(cs t).state` (agreeing on visible fluents)
    have hWFt : WellFormedDesc (activeDesc R (decodeK R (J.actAt t))) :=
      hValid.2.2.2.1 _ (fun m hm => ((mem_filter_iff _ _ m).mp hm).1)
    have hWFn : WellFormedDesc (activeDesc R (decodeK R (J.actAt (t + 1)))) :=
      hValid.2.2.2.1 _ (fun m hm => ((mem_filter_iff _ _ m).mp hm).1)
    have hStepValEq : singleStepTheory R (decodeK R (J.actAt t)) (J.flAt t) α[t] (decodeK R (J.actAt (t + 1))) (J.selAt t) =
        singleStepTheory R (decodeK R (J.actAt t)) (cs t).state α[t] (decodeK R (J.actAt (t + 1))) (J.selAt t) := by
      unfold singleStepTheory dynamicRulesRAT inertiaRulesRAT; dsimp only
      have hdyEq : (activeDesc R (decodeK R (J.actAt t))).dynamicLaws.filter
          (fun r => decide (r.act = α[t]) && r.afterCond.eval (J.flAt t) && targetApplicable (activeDesc R (decodeK R (J.actAt (t + 1)))) r) =
          (activeDesc R (decodeK R (J.actAt t))).dynamicLaws.filter
          (fun r => decide (r.act = α[t]) && r.afterCond.eval (cs t).state && targetApplicable (activeDesc R (decodeK R (J.actAt (t + 1)))) r) := by
        suffices ∀ (laws : List DynamicLaw), (∀ r, r ∈ laws → ∀ f, f ∈ r.afterCond.fluents → f ∈ (activeDesc R (decodeK R (J.actAt t))).sig.allFluents) →
            laws.filter (fun r => decide (r.act = α[t]) && r.afterCond.eval (J.flAt t) && targetApplicable (activeDesc R (decodeK R (J.actAt (t + 1)))) r) =
            laws.filter (fun r => decide (r.act = α[t]) && r.afterCond.eval (cs t).state && targetApplicable (activeDesc R (decodeK R (J.actAt (t + 1)))) r) from
          this _ (fun r hr => (hWFt.2.2.1 r hr).2.2.2)
        intro laws hsub
        induction laws with
        | nil => rfl
        | cons hd tl ih =>
          have hev := Formula.eval_congr_on_fluents hd.afterCond (J.flAt t) (cs t).state
            (fun f hf => hAgt f (hsub hd (List.Mem.head tl) f hf))
          unfold List.filter; rw [hev]
          cases (decide (hd.act = α[t]) && hd.afterCond.eval (cs t).state && targetApplicable (activeDesc R (decodeK R (J.actAt (t + 1)))) hd) with
          | true => exact congrArg (List.cons hd) (ih (fun r hr => hsub r (List.Mem.tail hd hr)))
          | false => exact ih (fun r hr => hsub r (List.Mem.tail hd hr))
      have hinEq : ((activeDesc R (decodeK R (J.actAt t))).sig.basicFluents.filter
          (fun f => containsNat (activeDesc R (decodeK R (J.actAt (t + 1)))).sig.basicFluents f)).map
          (fun f => CausalRule.mk (Head.lit ⟨f, J.flAt t f⟩) (Formula.ofLit ⟨f, J.flAt t f⟩)) =
          ((activeDesc R (decodeK R (J.actAt t))).sig.basicFluents.filter
          (fun f => containsNat (activeDesc R (decodeK R (J.actAt (t + 1)))).sig.basicFluents f)).map
          (fun f => CausalRule.mk (Head.lit ⟨f, (cs t).state f⟩) (Formula.ofLit ⟨f, (cs t).state f⟩)) := by
        suffices ∀ (bs : List Fluent), (∀ f, f ∈ bs → f ∈ (activeDesc R (decodeK R (J.actAt t))).sig.allFluents) →
            bs.map (fun f => CausalRule.mk (Head.lit ⟨f, J.flAt t f⟩) (Formula.ofLit ⟨f, J.flAt t f⟩)) =
            bs.map (fun f => CausalRule.mk (Head.lit ⟨f, (cs t).state f⟩) (Formula.ofLit ⟨f, (cs t).state f⟩)) from
          this _ (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl ((mem_filter_iff _ _ f).mp hf).1))
        intro bs hsub
        induction bs with
        | nil => rfl
        | cons hd tl ih =>
          show CausalRule.mk (Head.lit ⟨hd, J.flAt t hd⟩) (Formula.ofLit ⟨hd, J.flAt t hd⟩) :: _ =
               CausalRule.mk (Head.lit ⟨hd, (cs t).state hd⟩) (Formula.ofLit ⟨hd, (cs t).state hd⟩) :: _
          rw [hAgt hd (hsub hd (List.Mem.head tl)), ih (fun f hf => hsub f (List.Mem.tail hd hf))]
      rw [hdyEq, hinEq]
    have hStepBod : TheoryBodiesIn (activeDesc R (decodeK R (J.actAt (t + 1)))).sig.allFluents
        (singleStepTheory R (decodeK R (J.actAt t)) (cs t).state α[t] (decodeK R (J.actAt (t + 1))) (J.selAt t)) := by
      intro r hr f hf
      unfold singleStepTheory at hr; dsimp only at hr
      rw [mem_append_iff, mem_append_iff, mem_append_iff] at hr
      cases hr with
      | inr hinit =>
        match (mem_map_iff _ _ r).mp hinit with
        | ⟨_, _, hreq⟩ => rw [← hreq] at hf; cases hf
      | inl hr1 => cases hr1 with
        | inr hin =>
          match (mem_map_iff _ _ r).mp hin with
          | ⟨g, hgf, hreq⟩ =>
            rw [← hreq] at hf
            have hgb := (containsNat_iff _ g).mp ((mem_filter_iff _ _ g).mp hgf).2
            have hf' : f ∈ (Formula.ofLit ⟨g, (cs t).state g⟩).fluents := hf
            unfold Formula.ofLit at hf'
            have hfg : f = g := by
              cases hsg : (cs t).state g with
              | true => rw [hsg] at hf'; have hf1 : f ∈ [g] := hf'; cases hf1 with | head => rfl | tail _ hm => cases hm
              | false => rw [hsg] at hf'; have hf1 : f ∈ [g] := hf'; cases hf1 with | head => rfl | tail _ hm => cases hm
            exact hfg ▸ (mem_append_iff _ _ g).mpr (Or.inl hgb)
        | inl hr2 => cases hr2 with
          | inr hdyn =>
            match (mem_map_iff _ _ r).mp hdyn with
            | ⟨law, hlf, hreq⟩ =>
              rw [← hreq] at hf
              have hta := bool_and_right ((mem_filter_iff _ _ law).mp hlf).2
              exact (listSubset_iff _ _).mp (bool_and_right hta) f hf
          | inl hst =>
            match (mem_map_iff _ _ r).mp hst with
            | ⟨law, hlaw, hreq⟩ =>
              rw [← hreq] at hf
              exact (hWFn.2.1 law hlaw).2 f hf
    have hCEStepJ : IsCE (activeDesc R (decodeK R (J.actAt (t + 1)))).sig.allFluents
        (singleStepTheory R (decodeK R (J.actAt t)) (J.flAt t) α[t] (decodeK R (J.actAt (t + 1))) (J.selAt t))
        (J.flAt (t + 1)) := by
      rw [hStepValEq]
      have hCE1 : IsCE (activeDesc R (decodeK R (J.actAt (t + 1)))).sig.allFluents
          (singleStepTheory R (decodeK R (J.actAt t)) (cs t).state α[t] (decodeK R (J.actAt (t + 1))) (J.selAt t))
          (cs (t + 1)).state :=
        (IsCE_congr_rules halln (singleStepTheory_sameElems_K R hSt hSn (cs t).state α[t] (sel t))).mpr hCE
      exact (IsCE_congr_val hStepBod (agreeOn_symm hAgn)).mp hCE1
    refine ⟨hVisA, hNotBlk, hActV, hNextBit, hSelJ, ?_⟩
    exact (gammaStepFluentRules_iff_singleStep R hValid (J.actAt t) (J.actAt (t + 1))
      (J.flAt t) (J.flAt (t + 1)) α[t] (J.selAt t) hSelVisJ).mpr ⟨hAbsFl (t + 1), hCEStepJ⟩

/-! ### Corollary 2 (Fixed-Module Translation) & Corollary 3 (Bounded Planning `Gamma_h^plan`) -/

/-- **T6 (Corollary 2 — Fixed Module Set):** When `α` contains only non-reconfiguring actions,
    every `J ∈ CE(Gamma_h(R, <K, s0>, α))` keeps `K_t(J) = K_0(J)` for all `t ≤ h` and
    yields an ordinary `D[K_0(J)]` step at every time `t < h`. -/
theorem cor2_fixed_module_translation (R : RATSystem) (hValid : ValidRATSystem R)
    (K : List ModId) (s0 : Valuation) (α : List Action)
    (hNoReconf : ∀ a, a ∈ α → a.isReconf = false)
    (J : GammaInterp) (hGamma : GammaIsCE R ⟨K, s0⟩ α J) :
    (∀ t, t ≤ α.length → decodeK R (J.actAt t) = decodeK R (J.actAt 0)) ∧
    (∀ (t : Nat) (ht : t < α.length),
      ordTransition (activeDesc R (decodeK R (J.actAt 0))) (J.flAt t) α[t] (J.flAt (t + 1))) := by
  have ⟨_, _, _, _, _, hSteps⟩ := hGamma
  have hFix : ∀ t, t ≤ α.length → decodeK R (J.actAt t) = decodeK R (J.actAt 0) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkle
      have hk : k < α.length := Nat.lt_of_succ_le hkle
      have ⟨_, _, _, hNextBit, _, _⟩ := hSteps k hk
      have hnr : α[k].isReconf = false := hNoReconf α[k] ((mem_iff_exists_getElem α α[k]).mpr ⟨k, hk, rfl⟩)
      have hEqStep : decodeK R (J.actAt (k + 1)) = decodeK R (J.actAt k) := by
        unfold decodeK
        suffices ∀ (xs : List ModId), (∀ m, m ∈ xs → J.actAt (k + 1) m = J.actAt k m) →
            xs.filter (J.actAt (k + 1)) = xs.filter (J.actAt k) from
          this R.modules (fun m hm => by
            rw [hNextBit m hm]
            cases ha : α[k] with
            | ord _ => rfl
            | load _ => rw [ha] at hnr; exact Bool.noConfusion hnr
            | unload _ => rw [ha] at hnr; exact Bool.noConfusion hnr)
        intro xs hsub
        induction xs with
        | nil => rfl
        | cons hd tl ihx =>
          unfold List.filter; rw [hsub hd (List.Mem.head tl)]
          cases J.actAt k hd with
          | true => exact congrArg (List.cons hd) (ihx (fun m hm => hsub m (List.Mem.tail hd hm)))
          | false => exact ihx (fun m hm => hsub m (List.Mem.tail hd hm))
      exact Eq.trans hEqStep (ih (Nat.le_of_lt hk))
  refine ⟨hFix, ?_⟩
  intro t ht
  have ⟨_, hRatSteps⟩ := thm5_gamma_ce_implies_rat_execution R hValid ⟨K, s0⟩ α J hGamma
  have hst := hRatSteps t ht
  have hnr : α[t].isReconf = false := hNoReconf α[t] ((mem_iff_exists_getElem α α[t]).mpr ⟨t, ht, rfl⟩)
  cases ha : α[t] with
  | load _ => rw [ha] at hnr; exact Bool.noConfusion hnr
  | unload _ => rw [ha] at hnr; exact Bool.noConfusion hnr
  | ord aid =>
    rw [ha] at hst
    have hKt0 : decodeK R (J.actAt t) = decodeK R (J.actAt 0) := hFix t (Nat.le_of_lt ht)
    have hWF0 : WellFormedDesc (activeDesc R (decodeK R (J.actAt 0))) :=
      hValid.2.2.2.1 _ (fun m hm => ((mem_filter_iff _ _ m).mp hm).1)
    unfold decodeConfig at hst
    rw [hKt0] at hst
    exact ((prop1_fixed_module_equiv R _ _ hWF0 (J.flAt t) (J.flAt (t + 1)) aid).mp hst).2

/-- **Corollary 3 (Bounded Planning Predicate `GammaPlanIsCE`):** Model-level existential
    characterization (`∃ α, α.length = h ∧ GammaIsCE R c0 α J`) corresponding to selecting
    exactly one ground action `a_t` at each step `0 ≤ t < h`. -/
def GammaPlanIsCE (R : RATSystem) (c0 : RATConfig) (h : Nat) (J : GammaInterp) : Prop :=
  ∃ α : List Action, α.length = h ∧ GammaIsCE R c0 α J

/-- **T6 (Theorem 5 — Combined Exact Correspondence):** Packages both directions of
    Theorem 5 (`CE(Gamma_h)` ↔ `h`-step RAT execution); lifted to Tier-1
    `CausalTranslationBijectionSpec` in `thm5_satisfies_spec`. -/
theorem thm5_rat_causal_translation_bijection (R : RATSystem) (hValid : ValidRATSystem R)
    (c0 : RATConfig) (α : List Action) :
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
  ⟨fun J hG => thm5_gamma_ce_implies_rat_execution R hValid c0 α J hG,
   fun cs sel hSub0 hC0 hAdm0 hSteps =>
     thm5_rat_execution_implies_gamma_ce R hValid c0 α cs sel hSub0 hC0 hAdm0 hSteps⟩

/-! ### Tier-1 `CausalTranslationBijectionSpec` Certification Over Theorem 5 -/

/-- Valid `h`-step RAT execution trace `cs : Nat → RATConfig` starting at `c0`
    (up to active-module set equivalence `SameElems` and active-domain `AgreeOn`). -/
def IsRATExecutionTrace (R : RATSystem) (c0 : RATConfig) (α : List Action) (cs : Nat → RATConfig) : Prop :=
  SameElems (cs 0).active c0.active ∧
  AgreeOn (activeDesc R c0.active).sig.allFluents (cs 0).state c0.state ∧
  ratAdmissible R (cs 0) ∧
  ∀ (t : Nat) (ht : t < α.length),
    (match α[t] with
     | Action.ord _ => True
     | Action.load m => m ∈ R.modules
     | Action.unload m => m ∈ R.modules) ∧
    SameElems (cs (t + 1)).active (nextModules (cs t).active α[t]) ∧
    ratStep R (cs t) α[t] ⟨nextModules (cs t).active α[t], (cs (t + 1)).state⟩

private theorem sameElems_symm {α : Type} {xs ys : List α} (h : SameElems xs ys) : SameElems ys xs :=
  fun x => (h x).symm

private theorem sameElems_trans {α : Type} {xs ys zs : List α}
    (h1 : SameElems xs ys) (h2 : SameElems ys zs) : SameElems xs zs :=
  fun x => Iff.trans (h1 x) (h2 x)

private theorem nextModules_sameElems {K1 K2 : List ModId} (hK : SameElems K1 K2) (a : Action) :
    SameElems (nextModules K1 a) (nextModules K2 a) := by
  intro x
  cases a with
  | ord _ => exact hK x
  | load m =>
    unfold nextModules; dsimp only
    cases hc1 : containsNat K1 m with
    | true =>
      have hc2 : containsNat K2 m = true := (containsNat_iff K2 m).mpr ((hK m).mp ((containsNat_iff K1 m).mp hc1))
      rw [hc2]; exact hK x
    | false =>
      have hc2 : containsNat K2 m = false :=
        (containsNat_false_iff K2 m).mpr fun hm2 => by
          have ht := (containsNat_iff K1 m).mpr ((hK m).mpr hm2); rw [hc1] at ht; exact Bool.noConfusion ht
      rw [hc2]; show x ∈ K1 ++ [m] ↔ x ∈ K2 ++ [m]; rw [mem_append_iff, mem_append_iff, hK x]
  | unload m =>
    unfold nextModules; dsimp only
    rw [mem_filter_iff, mem_filter_iff, hK x]

private theorem nextModules_sub_modules (R : RATSystem) {K : List ModId} {a : Action}
    (hSub : ∀ m, m ∈ K → m ∈ R.modules)
    (hActMod : match a with | Action.ord _ => True | Action.load m => m ∈ R.modules | Action.unload m => m ∈ R.modules) :
    ∀ m, m ∈ nextModules K a → m ∈ R.modules := by
  intro m hm
  cases a with
  | ord _ => exact hSub m hm
  | unload m' => exact hSub m ((mem_filter_iff _ K m).mp hm).1
  | load m' =>
    unfold nextModules at hm; dsimp only at hm
    cases hc : containsNat K m' with
    | true => rw [hc] at hm; exact hSub m hm
    | false =>
      rw [hc] at hm
      cases (mem_append_iff K [m'] m).mp hm with
      | inl h1 => exact hSub m h1
      | inr h2 =>
        have heq : m = m' := by cases h2 with | head => rfl | tail _ h3 => cases h3
        exact heq ▸ hActMod

private theorem ratAdmissible_congr (R : RATSystem) (hValid : ValidRATSystem R)
    {K1 K2 : List ModId} (hSub1 : ∀ m, m ∈ K1 → m ∈ R.modules) (hK : SameElems K1 K2)
    {s1 s2 : Valuation} (hAg : AgreeOn (activeDesc R K1).sig.allFluents s1 s2)
    (hAdm1 : ratAdmissible R ⟨K1, s1⟩) : ratAdmissible R ⟨K2, s2⟩ := by
  have hWF1 : WellFormedDesc (activeDesc R K1) := hValid.2.2.2.1 K1 hSub1
  have hBF : basicFactRules (activeDesc R K1).sig.basicFluents s1 =
             basicFactRules (activeDesc R K1).sig.basicFluents s2 := by
    unfold basicFactRules
    suffices ∀ bs : List Fluent, (∀ f, f ∈ bs → f ∈ (activeDesc R K1).sig.allFluents) →
        bs.map (fun f => CausalRule.mk (Head.lit ⟨f, s1 f⟩) Formula.top) =
        bs.map (fun f => CausalRule.mk (Head.lit ⟨f, s2 f⟩) Formula.top) from
      this (activeDesc R K1).sig.basicFluents (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf))
    intro bs hsub
    induction bs with
    | nil => rfl
    | cons hd tl ih =>
      show CausalRule.mk (Head.lit ⟨hd, s1 hd⟩) Formula.top :: _ =
           CausalRule.mk (Head.lit ⟨hd, s2 hd⟩) Formula.top :: _
      rw [hAg hd (hsub hd (List.Mem.head tl)), ih (fun f hf => hsub f (List.Mem.tail hd hf))]
  have hBod : TheoryBodiesIn (activeDesc R K1).sig.allFluents (stateTheoryDesc (activeDesc R K1) s2) :=
    theoryBodies_append
      (basicFactRules_heads_bodies _ _ (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) s2).2
      (wf_heads_in_all _ hWF1).2
  have hCE1_s2 : IsCE (activeDesc R K1).sig.allFluents (stateTheoryDesc (activeDesc R K1) s2) s2 := by
    have hce := hAdm1.2
    unfold stateTheoryDesc at hce ⊢
    rw [hBF] at hce
    exact (IsCE_congr_val hBod hAg).mp hce
  have ⟨hb, _, hall, _, hst, _, _⟩ := activeDesc_sameElems R hK
  have hSR : SameElems (stateTheoryDesc (activeDesc R K1) s2) (stateTheoryDesc (activeDesc R K2) s2) := by
    intro r
    unfold stateTheoryDesc basicFactRules staticRules
    rw [mem_append_iff, mem_append_iff, mem_map_iff, mem_map_iff, mem_map_iff, mem_map_iff]
    constructor
    · intro h
      cases h with
      | inl h1 => match h1 with | ⟨f, hf, hq⟩ => exact Or.inl ⟨f, (hb f).mp hf, hq⟩
      | inr h1 => match h1 with | ⟨l, hl, hq⟩ => exact Or.inr ⟨l, (hst l).mp hl, hq⟩
    · intro h
      cases h with
      | inl h1 => match h1 with | ⟨f, hf, hq⟩ => exact Or.inl ⟨f, (hb f).mpr hf, hq⟩
      | inr h1 => match h1 with | ⟨l, hl, hq⟩ => exact Or.inr ⟨l, (hst l).mpr hl, hq⟩
  exact ⟨agreeOn_refl _ _, (IsCE_congr_rules hall hSR).mp hCE1_s2⟩

private theorem isEnabledRAT_congr (R : RATSystem) (hValid : ValidRATSystem R)
    {K1 K2 : List ModId} (hSub1 : ∀ m, m ∈ K1 → m ∈ R.modules) (hK : SameElems K1 K2)
    {s1 s2 : Valuation} (hAg : AgreeOn (activeDesc R K1).sig.allFluents s1 s2)
    (a : Action) (hEna1 : isEnabledRAT R K1 a s1 = true) :
    isEnabledRAT R K2 a s2 = true := by
  have hWF1 : WellFormedDesc (activeDesc R K1) := hValid.2.2.2.1 K1 hSub1
  have ⟨_, _, _, haS, _, _, hnxS⟩ := activeDesc_sameElems R hK
  have hED1 := bool_and_left hEna1
  have hRec1 := bool_and_right hEna1
  have hIn2 : containsAct (activeDesc R K2).sig.actions a = true :=
    (containsAct_iff _ a).mpr ((haS a).mp ((containsAct_iff _ a).mp (bool_and_left hED1)))
  have hNotBlk1 : isBlockedDesc (activeDesc R K1) a s1 = false := by
    have hnb := bool_and_right hED1
    cases hb : isBlockedDesc (activeDesc R K1) a s1 with
    | false => rfl
    | true => rw [hb] at hnb; exact Bool.noConfusion hnb
  have hNotBlk2 : isBlockedDesc (activeDesc R K2) a s2 = false := by
    apply (any_eq_false_iff _ (activeDesc R K2).nonExecLaws).mpr
    intro r hr2
    have hr1 : r ∈ (activeDesc R K1).nonExecLaws := (hnxS r).mpr hr2
    have hfs := (any_eq_false_iff _ (activeDesc R K1).nonExecLaws).mp hNotBlk1 r hr1
    have hev : r.cond.eval s2 = r.cond.eval s1 :=
      Formula.eval_congr_on_fluents r.cond s2 s1
        (fun f hf => (hAg f ((hWF1.2.2.2 r hr1).2 f hf)).symm)
    rw [hev]; exact hfs
  unfold isEnabledRAT isEnabledDesc
  rw [hIn2, hNotBlk2]
  cases a with
  | ord _ => rfl
  | load m =>
    dsimp only at hRec1
    have hnf1 : containsNat K1 m = false := by
      cases hc : containsNat K1 m with
      | false => rfl
      | true => rw [hc] at hRec1; exact Bool.noConfusion hRec1
    have hnf2 : containsNat K2 m = false :=
      (containsNat_false_iff K2 m).mpr fun hm2 => by
        have ht := (containsNat_iff K1 m).mpr ((hK m).mpr hm2); rw [hnf1] at ht; exact Bool.noConfusion ht
    dsimp only; rw [hnf2]; rfl
  | unload m =>
    have ht2 : containsNat K2 m = true :=
      (containsNat_iff K2 m).mpr ((hK m).mp ((containsNat_iff K1 m).mp hRec1))
    dsimp only; rw [ht2]; rfl

private theorem ratStep_congr_equiv (R : RATSystem) (hValid : ValidRATSystem R)
    {K1 K2 : List ModId} {s1 s2 s1' s2' : Valuation} {a : Action}
    (hSub1 : ∀ m, m ∈ K1 → m ∈ R.modules)
    (hActMod : match a with | Action.ord _ => True | Action.load m => m ∈ R.modules | Action.unload m => m ∈ R.modules)
    (hK : SameElems K1 K2)
    (hAg : AgreeOn (activeDesc R K1).sig.allFluents s1 s2)
    (hAg' : AgreeOn (activeDesc R (nextModules K1 a)).sig.allFluents s1' s2')
    (hStep1 : ratStep R ⟨K1, s1⟩ a ⟨nextModules K1 a, s1'⟩) :
    ratStep R ⟨K2, s2⟩ a ⟨nextModules K2 a, s2'⟩ := by
  have hSub1' := nextModules_sub_modules R hSub1 hActMod
  have hK' : SameElems (nextModules K1 a) (nextModules K2 a) := nextModules_sameElems hK a
  have hWF1 : WellFormedDesc (activeDesc R K1) := hValid.2.2.2.1 K1 hSub1
  have hWF1' : WellFormedDesc (activeDesc R (nextModules K1 a)) := hValid.2.2.2.1 _ hSub1'
  have ⟨hAdm1, hAdm1', hEna1, _, Y, hYmem1, hCE1⟩ := hStep1
  dsimp only at hEna1 hYmem1 hCE1
  have hAdm2 := ratAdmissible_congr R hValid hSub1 hK hAg hAdm1
  have hAdm2' := ratAdmissible_congr R hValid hSub1' hK' hAg' hAdm1'
  have hEna2 := isEnabledRAT_congr R hValid hSub1 hK hAg a hEna1
  have hYmem2 : Y ∈ combinedInit R K2 (nextModules K2 a) s2 := by
    cases a with
    | ord _ =>
      dsimp only [nextModules] at hYmem1 ⊢
      rw [combinedInit_self] at hYmem1 ⊢; exact hYmem1
    | unload m =>
      have hEmp : ∀ (K : List ModId), newModules K (nextModules K (Action.unload m)) = [] := by
        intro K; unfold newModules nextModules; dsimp only
        suffices ∀ (xs : List ModId), (∀ z, z ∈ xs → z ∈ K) →
            xs.filter (fun z => !(containsNat K z)) = [] from
          this _ (fun z hz => ((mem_filter_iff _ K z).mp hz).1)
        intro xs hsub
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
          unfold List.filter; rw [(containsNat_iff K hd).mpr (hsub hd (List.Mem.head tl))]
          exact ih (fun z hz => hsub z (List.Mem.tail hd hz))
      unfold combinedInit at hYmem1 ⊢
      rw [hEmp K1] at hYmem1; rw [hEmp K2]; exact hYmem1
    | load m =>
      have hRec1 := bool_and_right hEna1
      dsimp only at hRec1
      have hmNot1 : m ∉ K1 := fun hm => by
        have ht := (containsNat_iff K1 m).mpr hm; rw [ht] at hRec1; exact Bool.noConfusion hRec1
      have hmNot2 : m ∉ K2 := fun hm => hmNot1 ((hK m).mpr hm)
      have hN1 : nextModules K1 (Action.load m) = K1 ++ [m] := by
        unfold nextModules; dsimp only; rw [(containsNat_false_iff K1 m).mpr hmNot1]; rfl
      have hN2 : nextModules K2 (Action.load m) = K2 ++ [m] := by
        unfold nextModules; dsimp only; rw [(containsNat_false_iff K2 m).mpr hmNot2]; rfl
      rw [hN1, combinedInit_load R K1 m hmNot1 s1] at hYmem1
      rw [hN2, combinedInit_load R K2 m hmNot2 s2]
      rw [← (hValid.2.2.2.2 K1 m hSub1 hActMod hmNot1).1 s1 s2 hAg]
      exact hYmem1
  have hStepValEq : singleStepTheory R K1 s1 a (nextModules K1 a) Y =
                    singleStepTheory R K1 s2 a (nextModules K1 a) Y := by
    unfold singleStepTheory dynamicRulesRAT inertiaRulesRAT
    dsimp only
    have hDynEq :
        (activeDesc R K1).dynamicLaws.filter (fun r => decide (r.act = a) && r.afterCond.eval s1 && targetApplicable (activeDesc R (nextModules K1 a)) r) =
        (activeDesc R K1).dynamicLaws.filter (fun r => decide (r.act = a) && r.afterCond.eval s2 && targetApplicable (activeDesc R (nextModules K1 a)) r) := by
      suffices ∀ laws : List DynamicLaw,
          (∀ r, r ∈ laws → ∀ f, f ∈ r.afterCond.fluents → f ∈ (activeDesc R K1).sig.allFluents) →
          laws.filter (fun r => decide (r.act = a) && r.afterCond.eval s1 && targetApplicable (activeDesc R (nextModules K1 a)) r) =
          laws.filter (fun r => decide (r.act = a) && r.afterCond.eval s2 && targetApplicable (activeDesc R (nextModules K1 a)) r) from
        this (activeDesc R K1).dynamicLaws (fun r hr => (hWF1.2.2.1 r hr).2.2.2)
      intro laws hsub
      induction laws with
      | nil => rfl
      | cons hd tl ih =>
        have hev : hd.afterCond.eval s1 = hd.afterCond.eval s2 :=
          Formula.eval_congr_on_fluents hd.afterCond s1 s2 (fun f hf => hAg f (hsub hd (List.Mem.head tl) f hf))
        unfold List.filter; rw [hev]
        cases decide (hd.act = a) && hd.afterCond.eval s2 && targetApplicable (activeDesc R (nextModules K1 a)) hd with
        | true => exact congrArg (List.cons hd) (ih (fun r hr => hsub r (List.Mem.tail hd hr)))
        | false => exact ih (fun r hr => hsub r (List.Mem.tail hd hr))
    have hInEq :
        ((activeDesc R K1).sig.basicFluents.filter (fun f => containsNat (activeDesc R (nextModules K1 a)).sig.basicFluents f)).map
          (fun f => CausalRule.mk (Head.lit ⟨f, s1 f⟩) (Formula.ofLit ⟨f, s1 f⟩)) =
        ((activeDesc R K1).sig.basicFluents.filter (fun f => containsNat (activeDesc R (nextModules K1 a)).sig.basicFluents f)).map
          (fun f => CausalRule.mk (Head.lit ⟨f, s2 f⟩) (Formula.ofLit ⟨f, s2 f⟩)) := by
      suffices ∀ bs : List Fluent, (∀ f, f ∈ bs → f ∈ (activeDesc R K1).sig.allFluents) →
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, s1 f⟩) (Formula.ofLit ⟨f, s1 f⟩)) =
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, s2 f⟩) (Formula.ofLit ⟨f, s2 f⟩)) from
        this _ (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl ((mem_filter_iff _ _ f).mp hf).1))
      intro bs hsub
      induction bs with
      | nil => rfl
      | cons hd tl ih =>
        show CausalRule.mk (Head.lit ⟨hd, s1 hd⟩) (Formula.ofLit ⟨hd, s1 hd⟩) :: _ =
             CausalRule.mk (Head.lit ⟨hd, s2 hd⟩) (Formula.ofLit ⟨hd, s2 hd⟩) :: _
        rw [hAg hd (hsub hd (List.Mem.head tl)), ih (fun f hf => hsub f (List.Mem.tail hd hf))]
    rw [hDynEq, hInEq]
  have hStepBod : TheoryBodiesIn (activeDesc R (nextModules K1 a)).sig.allFluents
      (singleStepTheory R K1 s2 a (nextModules K1 a) Y) := by
    intro r hr f hf
    unfold singleStepTheory at hr
    cases (mem_append_iff _ (initRules Y) r).mp hr with
    | inr hinit =>
      match (mem_map_iff _ Y r).mp hinit with
      | ⟨_, _, hreq⟩ => rw [← hreq] at hf; cases hf
    | inl hr1 => cases (mem_append_iff _ (inertiaRulesRAT _ _ s2) r).mp hr1 with
      | inr hin =>
        match (mem_map_iff _ _ r).mp hin with
        | ⟨g, hg, hreq⟩ =>
          rw [← hreq] at hf
          have hgb : g ∈ (activeDesc R (nextModules K1 a)).sig.basicFluents :=
            (containsNat_iff _ g).mp ((mem_filter_iff _ _ g).mp hg).2
          have hf' : f ∈ (Formula.ofLit ⟨g, s2 g⟩).fluents := hf
          unfold Formula.ofLit at hf'
          have hfg : f = g := by
            cases hsg : s2 g with
            | true => rw [hsg] at hf'; have hf1 : f ∈ [g] := hf'; cases hf1 with | head => rfl | tail _ hm => cases hm
            | false => rw [hsg] at hf'; have hf1 : f ∈ [g] := hf'; cases hf1 with | head => rfl | tail _ hm => cases hm
          exact hfg ▸ (mem_append_iff _ _ g).mpr (Or.inl hgb)
      | inl hr2 => cases (mem_append_iff (staticRules _) (dynamicRulesRAT _ _ s2 a) r).mp hr2 with
        | inr hdyn =>
          match (mem_map_iff _ _ r).mp hdyn with
          | ⟨law, hlf, hreq⟩ =>
            rw [← hreq] at hf
            have hta := bool_and_right ((mem_filter_iff _ _ law).mp hlf).2
            exact (listSubset_iff _ _).mp (bool_and_right hta) f hf
        | inl hst =>
          match (mem_map_iff _ _ r).mp hst with
          | ⟨law, hlaw, hreq⟩ =>
            rw [← hreq] at hf
            exact (hWF1'.2.1 law hlaw).2 f hf
  rw [hStepValEq] at hCE1
  have hCE1_s2' : IsCE (activeDesc R (nextModules K1 a)).sig.allFluents
      (singleStepTheory R K1 s2 a (nextModules K1 a) Y) s2' :=
    (IsCE_congr_val hStepBod hAg').mp hCE1
  have hCE2 : IsCE (activeDesc R (nextModules K2 a)).sig.allFluents
      (singleStepTheory R K2 s2 a (nextModules K2 a) Y) s2' :=
    (IsCE_congr_rules (activeDesc_sameElems R hK').2.2.1 (singleStepTheory_sameElems_K R hK hK' s2 a Y)).mp hCE1_s2'
  exact ⟨hAdm2, hAdm2', hEna2, rfl, Y, hYmem2, hCE2⟩

private theorem finite_choice_lits {P : Nat → List Lit → Prop} :
    ∀ (n : Nat), (∀ t, t < n → ∃ Y, P t Y) → ∃ sel : Nat → List Lit, ∀ t, t < n → P t (sel t)
  | 0, _ => ⟨fun _ => [], fun _ ht => False.elim (Nat.not_lt_zero _ ht)⟩
  | n + 1, h => by
    have ⟨sel0, hsel0⟩ := finite_choice_lits n (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have ⟨Yn, hYn⟩ := h n (Nat.lt_succ_self n)
    refine ⟨fun t => if decide (t = n) then Yn else sel0 t, fun t ht => ?_⟩
    cases hdec : decide (t = n) with
    | true =>
      dsimp only; rw [hdec]
      have htn : t = n := of_decide_eq_true hdec
      show P t Yn; rw [htn]; exact hYn
    | false =>
      dsimp only; rw [hdec]
      have hne : t ≠ n := fun heq => by rw [decide_eq_true heq] at hdec; exact Bool.noConfusion hdec
      show P t (sel0 t); exact hsel0 t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht) hne)

private def canonActive (K0 : List ModId) (α : List Action) : Nat → List ModId
  | 0 => K0
  | t + 1 => match nthActOpt α t with
    | some a => nextModules (canonActive K0 α t) a
    | none => canonActive K0 α t

/-- **T6 Tier-1 Spec Certification:** Theorem 5 directly satisfies Tier-1
    `CausalTranslationBijectionSpec` linking `IsRATExecutionTrace`, `GammaIsCE`, and `DecodesTrace`
    (zero `Classical.choice`, zero `Quot.sound`). -/
theorem thm5_satisfies_spec (R : RATSystem) (hValid : ValidRATSystem R)
    (c0 : RATConfig) (hSub0 : ∀ m, m ∈ c0.active → m ∈ R.modules) (α : List Action) :
    CausalTranslationBijectionSpec
      (IsRATExecutionTrace R c0 α)
      (GammaIsCE R c0 α)
      (DecodesTrace R α.length) := by
  have ⟨hFwd, hRev⟩ := thm5_rat_causal_translation_bijection R hValid c0 α
  intro cs
  constructor
  · intro ⟨hSame0, hAg0, hAdmCs0, hSteps⟩
    let cs' : Nat → RATConfig := fun t =>
      if t = 0 then c0 else ⟨canonActive c0.active α t, (cs t).state⟩
    have hCs'0 : cs' 0 = c0 := rfl
    have hCs'Next : ∀ (t : Nat) (ht : t < α.length),
        (cs' (t + 1)).active = nextModules (cs' t).active α[t] := by
      intro t ht
      show canonActive c0.active α (t + 1) = nextModules (cs' t).active α[t]
      unfold canonActive
      rw [nthActOpt_eq_getElem α t ht]
      cases t with
      | zero => rfl
      | succ k => rfl
    have hEquiv : ∀ (t : Nat), t ≤ α.length →
        SameElems (cs t).active (cs' t).active ∧
        AgreeOn (activeDesc R (cs t).active).sig.allFluents (cs t).state (cs' t).state ∧
        (∀ m, m ∈ (cs t).active → m ∈ R.modules) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hall0 := (activeDesc_sameElems R hSame0).2.2.1
        exact ⟨hSame0, fun f hf => hAg0 f ((hall0 f).mp hf), fun m hm => hSub0 m ((hSame0 m).mp hm)⟩
      | succ k ih =>
        intro hkle
        have hk : k < α.length := Nat.lt_of_succ_le hkle
        have ⟨hSameK, _, hSubK⟩ := ih (Nat.le_of_lt hk)
        have ⟨hActMod, hSameNextCs, _⟩ := hSteps k hk
        have hSameNext : SameElems (cs (k + 1)).active (cs' (k + 1)).active := by
          rw [hCs'Next k hk]
          exact sameElems_trans hSameNextCs (nextModules_sameElems hSameK α[k])
        have hSubNext : ∀ m, m ∈ (cs (k + 1)).active → m ∈ R.modules := fun m hm =>
          nextModules_sub_modules R hSubK hActMod m ((hSameNextCs m).mp hm)
        exact ⟨hSameNext, agreeOn_refl _ _, hSubNext⟩
    have hAdmC0 : ratAdmissible R c0 :=
      have ⟨hS0, hA0, hSubCs0⟩ := hEquiv 0 (Nat.zero_le _)
      ratAdmissible_congr R hValid hSubCs0 hS0 hA0 hAdmCs0
    have hSteps' : ∀ (t : Nat) (ht : t < α.length),
        (match α[t] with | Action.ord _ => True | Action.load m => m ∈ R.modules | Action.unload m => m ∈ R.modules) ∧
        ratStep R (cs' t) α[t] (cs' (t + 1)) := by
      intro t ht
      have ⟨hSameT, hAgT, hSubT⟩ := hEquiv t (Nat.le_of_lt ht)
      have ⟨hActMod, _, hRatT⟩ := hSteps t ht
      refine ⟨hActMod, ?_⟩
      have hst := ratStep_congr_equiv R hValid hSubT hActMod hSameT hAgT (agreeOn_refl _ _) hRatT
      show ratStep R (cs' t) α[t] ⟨canonActive c0.active α (t + 1), (cs (t + 1)).state⟩
      have hactEq : canonActive c0.active α (t + 1) = nextModules (cs' t).active α[t] := hCs'Next t ht
      rw [hactEq]
      exact hst
    have ⟨sel, hSel⟩ := finite_choice_lits α.length (P := fun t Y =>
        match nthActOpt α t with
        | some a =>
          Y ∈ combinedInit R (cs' t).active (cs' (t + 1)).active (cs' t).state ∧
          IsCE (activeDesc R (cs' (t + 1)).active).sig.allFluents
            (singleStepTheory R (cs' t).active (cs' t).state a (cs' (t + 1)).active Y)
            (cs' (t + 1)).state
        | none => True)
      (fun t ht => by
        rw [nthActOpt_eq_getElem α t ht]; dsimp only
        exact (hSteps' t ht).2.2.2.2.2)
    have hRevSteps : ∀ (t : Nat) (ht : t < α.length),
        (match α[t] with | Action.ord _ => True | Action.load m => m ∈ R.modules | Action.unload m => m ∈ R.modules) ∧
        ratAdmissible R (cs' t) ∧
        ratAdmissible R (cs' (t + 1)) ∧
        isEnabledRAT R (cs' t).active α[t] (cs' t).state = true ∧
        (cs' (t + 1)).active = nextModules (cs' t).active α[t] ∧
        sel t ∈ combinedInit R (cs' t).active (cs' (t + 1)).active (cs' t).state ∧
        IsCE (activeDesc R (cs' (t + 1)).active).sig.allFluents
          (singleStepTheory R (cs' t).active (cs' t).state α[t] (cs' (t + 1)).active (sel t))
          (cs' (t + 1)).state := by
      intro t ht
      have ⟨hActMod, hRat⟩ := hSteps' t ht
      have hSt := hSel t ht
      rw [nthActOpt_eq_getElem α t ht] at hSt; dsimp only at hSt
      exact ⟨hActMod, hRat.1, hRat.2.1, hRat.2.2.1, hRat.2.2.2.1, hSt.1, hSt.2⟩
    have ⟨hG, hDec'⟩ := hRev cs' sel hSub0 hCs'0 hAdmC0 hRevSteps
    refine ⟨encodeTraceToGamma R α cs' sel, hG, ?_⟩
    intro t htle
    have ⟨hDecK, hDecAg⟩ := hDec' t htle
    have ⟨hSameT, hAgT, _⟩ := hEquiv t htle
    refine ⟨sameElems_trans hDecK (sameElems_symm hSameT), ?_⟩
    intro f hf
    have hfCs : f ∈ (activeDesc R (cs t).active).sig.allFluents :=
      ((activeDesc_sameElems R (sameElems_trans hDecK (sameElems_symm hSameT))).2.2.1 f).mp hf
    exact Eq.trans (hDecAg f hf) (hAgT f hfCs).symm
  · intro ⟨J, hGamma, hDec⟩
    have ⟨hAdmJ0, hStepsJ⟩ := hFwd J hGamma
    have hSameJ0C0 : SameElems (decodeK R (J.actAt 0)) c0.active := by
      intro m
      unfold decodeK
      rw [mem_filter_iff]
      constructor
      · intro ⟨hm, ha⟩
        rw [hGamma.1 m hm] at ha
        exact (containsNat_iff c0.active m).mp ha
      · intro hm
        exact ⟨hSub0 m hm, by rw [hGamma.1 m (hSub0 m hm)]; exact (containsNat_iff c0.active m).mpr hm⟩
    have ⟨hSameJ0Cs0, hAgJ0Cs0⟩ := hDec 0 (Nat.zero_le _)
    have hSameCs0C0 : SameElems (cs 0).active c0.active :=
      sameElems_trans (sameElems_symm hSameJ0Cs0) hSameJ0C0
    have hAgCs0C0 : AgreeOn (activeDesc R c0.active).sig.allFluents (cs 0).state c0.state := by
      intro f hf
      have hfJ0 : f ∈ (activeDesc R (decodeK R (J.actAt 0))).sig.allFluents :=
        ((activeDesc_sameElems R hSameJ0C0).2.2.1 f).mpr hf
      exact Eq.trans (hAgJ0Cs0 f hfJ0).symm (hGamma.2.1 f hfJ0)
    have hSubJ : ∀ t, ∀ m, m ∈ decodeK R (J.actAt t) → m ∈ R.modules :=
      fun _ m hm => ((mem_filter_iff _ R.modules m).mp hm).1
    have hAdmCs0 : ratAdmissible R (cs 0) :=
      ratAdmissible_congr R hValid (hSubJ 0) hSameJ0Cs0 hAgJ0Cs0 hAdmJ0
    refine ⟨hSameCs0C0, hAgCs0C0, hAdmCs0, ?_⟩
    intro t ht
    have ⟨_, _, hActV, hNextBit, _, _⟩ := hGamma.2.2.2.2.2 t ht
    have hActMod : match α[t] with | Action.ord _ => True | Action.load m => m ∈ R.modules | Action.unload m => m ∈ R.modules := by
      cases ha : α[t] with
      | ord _ => trivial
      | load m => rw [ha] at hActV; exact hActV.1
      | unload m => rw [ha] at hActV; exact hActV.1
    have ⟨hSameJt, hAgJt⟩ := hDec t (Nat.le_of_lt ht)
    have ⟨hSameJn, hAgJn⟩ := hDec (t + 1) ht
    have hSameNextJ : SameElems (decodeK R (J.actAt (t + 1))) (nextModules (decodeK R (J.actAt t)) α[t]) := by
      intro x
      have h1 : x ∈ decodeK R (J.actAt (t + 1)) ↔ x ∈ decodeK R (nextActBit (J.actAt t) α[t]) := by
        unfold decodeK; rw [mem_filter_iff, mem_filter_iff]
        exact ⟨fun ⟨hm, ha⟩ => ⟨hm, (hNextBit x hm) ▸ ha⟩, fun ⟨hm, ha⟩ => ⟨hm, (hNextBit x hm).symm ▸ ha⟩⟩
      exact Iff.trans h1 (decodeK_nextActBit_sameElems R (J.actAt t) α[t] hActV x)
    have hSameNextCs : SameElems (cs (t + 1)).active (nextModules (cs t).active α[t]) :=
      sameElems_trans (sameElems_symm hSameJn)
        (sameElems_trans hSameNextJ (nextModules_sameElems hSameJt α[t]))
    have hAgNextJ : AgreeOn (activeDesc R (nextModules (decodeK R (J.actAt t)) α[t])).sig.allFluents
        (J.flAt (t + 1)) (cs (t + 1)).state := by
      intro f hf
      exact hAgJn f (((activeDesc_sameElems R hSameNextJ).2.2.1 f).mpr hf)
    have hRatCs : ratStep R (cs t) α[t] ⟨nextModules (cs t).active α[t], (cs (t + 1)).state⟩ :=
      ratStep_congr_equiv R hValid (hSubJ t) hActMod hSameJt hAgJt hAgNextJ (hStepsJ t ht)
    exact ⟨hActMod, hSameNextCs, hRatCs⟩

/-- **T6 (Corollary 3):** Decoded causal explanations of `Gamma_h^plan(R, C0)` correspond
    to valid length-`h` RAT executions with chosen action sequence `α`. -/
theorem cor3_bounded_planning_encoding (R : RATSystem) (hValid : ValidRATSystem R)
    (c0 : RATConfig) (h : Nat) (J : GammaInterp)
    (hPlan : GammaPlanIsCE R c0 h J) :
    ∃ (α : List Action), ∃ (hlen : α.length = h),
      ratAdmissible R (decodeConfig R J 0) ∧
      (∀ (t : Nat) (ht : t < h),
        let a := α[t]'(hlen.symm ▸ ht)
        J.occAt t a = true ∧
        (∀ b, b ≠ a → J.occAt t b = false) ∧
        ratStep R (decodeConfig R J t) a
          ⟨nextModules (decodeK R (J.actAt t)) a, J.flAt (t + 1)⟩) := by
  match hPlan with
  | ⟨α, hlen, hGamma⟩ =>
    have ⟨hAdm0, hSteps⟩ := thm5_gamma_ce_implies_rat_execution R hValid c0 α J hGamma
    have hOcc := hGamma.2.2.2.2.1
    refine ⟨α, hlen, hAdm0, ?_⟩
    intro t ht
    have ht' : t < α.length := hlen.symm ▸ ht
    refine ⟨by rw [hOcc t ht' α[t]]; exact decide_eq_true rfl, ?_, hSteps t ht'⟩
    intro b hne
    rw [hOcc t ht' b]
    exact bool_eq_false_of_not_true (fun hd => hne (of_decide_eq_true hd))

/-! ### T6 Sharpness Witness: Dropped `vis(f)` Guard Permits Phantom Inertia -/

/-- Buggy translation rule omitting the `vis(f)^0` guard on inertia for private fluent `reg = 1`:
    `reg^1 ⇐ reg^0 ∧ reg^1` and `¬reg^1 ⇐ ¬reg^0 ∧ ¬reg^1` without `vis(reg)^0` or absent-fluent rule. -/
def buggyNoVisInertiaTheory (reg0 : Bool) : CausalTheory :=
  [ ⟨Head.lit ⟨1, reg0⟩, Formula.ofLit ⟨1, reg0⟩⟩ ]

/-- **T6 Sharpness Witness:** Dropping `vis(f)` inertia guards and the absent-fluent rule
    `¬f^0 ⇐ ¬vis(f)^0` lets phantom state `reg^0 = true` (from when module `cal` was inactive!)
    leak via bogus inertia into `reg^1 = true`, whereas the guarded translation forces `reg^1 = false`. -/
theorem t6_dropped_vis_phantom_inertia_counterexample :
    -- With buggy unguarded inertia from phantom `reg0 = true`, `reg1 = true` is causally explained!
    IsCE [1] (buggyNoVisInertiaTheory true) (fun _ => true) ∧
    -- With guarded visibility (`vis(reg)^0 = false` -> inertia disabled + init `¬reg ⇐ ⊤`),
    -- `reg1 = true` is REFUTED and ONLY `reg1 = false` is causally explained!
    (¬ IsCE [1] [⟨Head.lit ⟨1, false⟩, Formula.top⟩] (fun _ => true)) ∧
    IsCE [1] [⟨Head.lit ⟨1, false⟩, Formula.top⟩] (fun _ => false) := by
  refine ⟨(isCE_iff_IsCE _ _ _).mp (by decide), ?_, (isCE_iff_IsCE _ _ _).mp (by decide)⟩
  intro hce
  have hfalse : isCE [1] [⟨Head.lit ⟨1, false⟩, Formula.top⟩] (fun _ => true) = false := by decide
  have htrue := (isCE_iff_IsCE _ _ _).mpr hce
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

end ActionCert.CausalTranslation
