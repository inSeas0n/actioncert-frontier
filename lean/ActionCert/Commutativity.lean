/-
  ActionCert.Commutativity — T5 (Thm. 3 Load-Order Commutativity & Sec. 5.5 Sharpness Witnesses)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Formalizes Section 5.5 of Jianmin Ji (arXiv:2611.12300):
  - T5 (Thm. 3): For jointly independent inactive modules `M, N` over `K` satisfying
    (i) unique base closure `Cl_K(Base_K(s)) = {s}`, (ii) both loads enabled,
    (iii) unchanged initializers Eq. (10), and (iv) no basic-fluent heads in static laws,
    `Post_{load(M), load(N)}(C) = Post_{load(N), load(M)}(C) ≠ ∅`.
  - T5 Sharpness Witness A (Sec. 5.5): Violating Hyp. (iv) via `caused x if x` makes
    `{x, ¬y}` reachable under `load(M); load(N)` but unreachable under `load(N); load(M)`.
  - T5 Sharpness Witness B (Sec. 5.5): `unload(M); load(M)` resets `connected` to `false`
    rather than restoring prior private state `{connected = true}`.
-/
import ActionCert.Preservation

namespace ActionCert.Commutativity

open ConstellationCore
open ConstellationCore.CertComb
open ActionCert.Spec
open ActionCert.Syntax
open ActionCert.Semantics
open ActionCert.FixedAndUnique
open ActionCert.Preservation

/-! ### Hypothesis (iv): No Basic-Fluent Heads in Static Laws & `Succ^0` Collapse -/

/-- Hypothesis (iv) of Theorem 3: every static law head is `⊥` or a defined literal (never basic). -/
def NoBasicStaticHeads (D : ActionDesc) : Prop :=
  ∀ r, r ∈ D.staticLaws → ∀ l, r.head = Head.lit l → l.fluent ∉ D.sig.basicFluents

/-- When `D` has no basic-fluent static heads, `v ∈ Succ^0_D(s)` forces `AgreeOn basicFluents s v`
    and `v ∈ Cl_D(Base_D(s))`. -/
theorem succ0_implies_inClosure_of_noBasicStatic (D : ActionDesc)
    (hNoBas : NoBasicStaticHeads D) (s v : Valuation)
    (hSucc0 : IsCE D.sig.allFluents (succ0Theory D s) v) :
    inClosureDesc D s v := by
  have ⟨hbot, hat⟩ := hSucc0
  have hAgBas : AgreeOn D.sig.basicFluents s v := by
    intro f hfb
    have ⟨⟨r, hr, hh, _⟩, _⟩ := hat f ((mem_append_iff _ _ f).mpr (Or.inl hfb))
    cases (mem_append_iff (staticRules D) (ordInertiaRules D s) r).mp hr with
    | inl hst =>
      match (mem_map_iff _ D.staticLaws r).mp hst with
      | ⟨law, hlaw, hreq⟩ =>
        rw [← hreq] at hh
        exact False.elim (hNoBas law hlaw ⟨f, v f⟩ hh hfb)
    | inr hin =>
      match (mem_map_iff _ D.sig.basicFluents r).mp hin with
      | ⟨g, _, hreq⟩ =>
        rw [← hreq] at hh
        have hl := Head.lit.inj hh
        have hgf : g = f := congrArg Lit.fluent hl
        have hpos : s g = v f := congrArg Lit.pos hl
        rw [hgf] at hpos
        exact hpos
  refine ⟨hAgBas, ?_, ?_⟩
  · intro r hr hh
    cases (mem_append_iff (basicFactRules D.sig.basicFluents s) (staticRules D) r).mp hr with
    | inl hbf =>
      match (mem_map_iff _ D.sig.basicFluents r).mp hbf with
      | ⟨_, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
    | inr hst => exact hbot r ((mem_append_iff _ _ r).mpr (Or.inl hst)) hh
  · intro f hf
    have ⟨⟨r, hr, hh, hb⟩, hno⟩ := hat f hf
    cases (mem_append_iff D.sig.basicFluents D.sig.definedFluents f).mp hf with
    | inl hfb =>
      refine ⟨⟨⟨Head.lit ⟨f, s f⟩, Formula.top⟩,
        (mem_append_iff _ _ _).mpr (Or.inl ((mem_map_iff _ _ _).mpr ⟨f, hfb, rfl⟩)),
        by rw [hAgBas f hfb], rfl⟩, ?_⟩
      intro r' hr' hh'
      cases (mem_append_iff (basicFactRules D.sig.basicFluents s) (staticRules D) r').mp hr' with
      | inl hbf =>
        match (mem_map_iff _ D.sig.basicFluents r').mp hbf with
        | ⟨g, hgb, hreq⟩ =>
          rw [← hreq] at hh'
          have hl := Head.lit.inj hh'
          have hgf : g = f := congrArg Lit.fluent hl
          have hpos : s g = !(v f) := congrArg Lit.pos hl
          rw [hgf, hAgBas f hfb] at hpos
          cases hvf : v f with
          | true => rw [hvf] at hpos; exact Bool.noConfusion hpos
          | false => rw [hvf] at hpos; exact Bool.noConfusion hpos
      | inr hst => exact hno r' ((mem_append_iff _ _ r').mpr (Or.inl hst)) hh'
    | inr hfd =>
      constructor
      · cases (mem_append_iff (staticRules D) (ordInertiaRules D s) r).mp hr with
        | inl hst => exact ⟨r, (mem_append_iff _ _ r).mpr (Or.inr hst), hh, hb⟩
        | inr hin =>
          match (mem_map_iff _ D.sig.basicFluents r).mp hin with
          | ⟨g, hgb, hreq⟩ =>
            rw [← hreq] at hh
            have hgf : g = f := congrArg Lit.fluent (Head.lit.inj hh)
            have hfb : f ∈ D.sig.basicFluents := hgf ▸ hgb
            exact ⟨⟨Head.lit ⟨f, s f⟩, Formula.top⟩,
              (mem_append_iff _ _ _).mpr (Or.inl ((mem_map_iff _ _ _).mpr ⟨f, hfb, rfl⟩)),
              by rw [hAgBas f hfb], rfl⟩
      · intro r' hr' hh'
        cases (mem_append_iff (basicFactRules D.sig.basicFluents s) (staticRules D) r').mp hr' with
        | inl hbf =>
          match (mem_map_iff _ D.sig.basicFluents r').mp hbf with
          | ⟨g, hgb, hreq⟩ =>
            rw [← hreq] at hh'
            have hl := Head.lit.inj hh'
            have hgf : g = f := congrArg Lit.fluent hl
            have hpos : s g = !(v f) := congrArg Lit.pos hl
            rw [hgf, hAgBas f (hgf ▸ hgb)] at hpos
            cases hvf : v f with
            | true => rw [hvf] at hpos; exact Bool.noConfusion hpos
            | false => rw [hvf] at hpos; exact Bool.noConfusion hpos
        | inr hst => exact hno r' ((mem_append_iff _ _ r').mpr (Or.inl hst)) hh'

/-- Under Hypothesis (i) (`Cl_K(Base_K(s)) = {s}`) and Hypothesis (iv) (`NoBasicStaticHeads`),
    `Succ^0_K(s)` collapses to `{s}` (up to `AgreeOn F[K]`). -/
theorem succ0_singleton_of_unique_and_noBasicStatic (R : RATSystem) (K : List ModId) (s : Valuation)
    (hAdm : isAdmissibleDesc (activeDesc R K) s)
    (hUniq : UniqueClosureSpec (activeDesc R K).sig.allFluents (inClosureDesc (activeDesc R K) s))
    (hNoBas : NoBasicStaticHeads (activeDesc R K)) (v : Valuation) :
    InSucc0 R K s v → AgreeOn (activeDesc R K).sig.allFluents v s := by
  intro hS0
  exact hUniq v s (succ0_implies_inClosure_of_noBasicStatic (activeDesc R K) hNoBas s v hS0) hAdm

/-! ### T5: Theorem 3 (Jointly Independent Module-Load Commutativity, Section 5.5) -/

/-- Two distinct inactive modules `m, n ∉ K` are jointly independent over `K` (Sec. 5.5). -/
def JointlyIndependent (R : RATSystem) (K : List ModId) (m n : ModId) : Prop :=
  m ≠ n ∧
  IsIndependentExt R K m ∧
  IsIndependentExt R K n ∧
  (∀ f, f ∈ (R.modOf m).desc.sig.allFluents → f ∉ (R.modOf n).desc.sig.allFluents) ∧
  (∀ a, a ∈ (R.modOf m).desc.sig.actions → a ∉ (R.modOf n).desc.sig.actions)

/-- Equation (10): Initializers of `m` and `n` are unchanged by loading the other module over `K`. -/
def InitUnchanged (R : RATSystem) (K : List ModId) (m n : ModId) (s : Valuation) : Prop :=
  (∀ v, AgreeOn (activeDesc R K).sig.allFluents v s → (R.modOf m).initFn v = (R.modOf m).initFn s) ∧
  (∀ v, AgreeOn (activeDesc R K).sig.allFluents v s → (R.modOf n).initFn v = (R.modOf n).initFn s)

/-- Symmetry of `JointlyIndependent` in `(m, n)`. -/
theorem jointlyIndependent_symm {R : RATSystem} {K : List ModId} {m n : ModId}
    (h : JointlyIndependent R K m n) : JointlyIndependent R K n m :=
  ⟨fun heq => h.1 heq.symm, h.2.2.1, h.2.1,
   fun f hfN hfM => h.2.2.2.1 f hfM hfN,
   fun a haN haM => h.2.2.2.2 a haM haN⟩

/-- Symmetry of `InitUnchanged` in `(m, n)`. -/
theorem initUnchanged_symm {R : RATSystem} {K : List ModId} {m n : ModId} {s : Valuation}
    (h : InitUnchanged R K m n s) : InitUnchanged R K n m s :=
  ⟨h.2, h.1⟩

private theorem noBasicStatic_union (d1 d2 : ActionDesc)
    (hDisj : ∀ f, f ∈ d1.sig.allFluents → f ∉ d2.sig.allFluents)
    (hWF1 : WellFormedDesc d1) (hWF2 : WellFormedDesc d2)
    (h1 : NoBasicStaticHeads d1) (h2 : NoBasicStaticHeads d2) :
    NoBasicStaticHeads (unionDesc d1 d2) := by
  intro r hr l hh hfb
  cases (mem_append_iff d1.staticLaws d2.staticLaws r).mp hr with
  | inl hr1 =>
    cases (mem_append_iff d1.sig.basicFluents d2.sig.basicFluents l.fluent).mp hfb with
    | inl hb1 => exact h1 r hr1 l hh hb1
    | inr hb2 =>
      exact hDisj l.fluent ((hWF1.2.1 r hr1).1 l hh) ((mem_append_iff _ _ _).mpr (Or.inl hb2))
  | inr hr2 =>
    cases (mem_append_iff d1.sig.basicFluents d2.sig.basicFluents l.fluent).mp hfb with
    | inl hb1 =>
      exact hDisj l.fluent ((mem_append_iff _ _ _).mpr (Or.inl hb1)) ((hWF2.2.1 r hr2).1 l hh)
    | inr hb2 => exact h2 r hr2 l hh hb2

private theorem indep_lifts_over_sibling (R : RATSystem) (K : List ModId) (m n : ModId)
    (hJI : JointlyIndependent R K m n)
    (hLoadNInK : Action.load n ∈ (activeDesc R K).sig.actions) :
    IsIndependentExt R (K ++ [m]) n := by
  let DK := activeDesc R K
  let M := R.modOf m
  let N := R.modOf n
  have hmn : m ≠ n := hJI.1
  have hIndM := hJI.2.1
  have hIndN := hJI.2.2.1
  have hDisjMN_F := hJI.2.2.2.1
  have hDisjMN_A := hJI.2.2.2.2
  have hWFK : WellFormedDesc DK := hIndM.2.1
  have hWFM : WellFormedDesc M.desc := hIndM.2.2.1
  have hWFN : WellFormedDesc N.desc := hIndN.2.2.1
  have hDisjMK_F := hIndM.2.2.2.1
  have hDisjNK_F := hIndN.2.2.2.1
  have hCompatKM : Signature.compatible DK.sig M.desc.sig = true := by
    unfold Signature.compatible
    rw [(listsDisjoint_iff _ _).mpr (fun f hfK hfM =>
          hDisjMK_F f ((mem_append_iff _ _ f).mpr (Or.inr hfM)) ((mem_append_iff _ _ f).mpr (Or.inl hfK))),
        (listsDisjoint_iff _ _).mpr (fun f hfM hfK =>
          hDisjMK_F f ((mem_append_iff _ _ f).mpr (Or.inl hfM)) ((mem_append_iff _ _ f).mpr (Or.inr hfK)))]
    rfl
  have hWFU : WellFormedDesc (activeDesc R (K ++ [m])) := by
    rw [activeDesc_append_singleton]
    refine ⟨unionDesc_basic_disjoint_defined DK M.desc hWFK hWFM hCompatKM, ?_, ?_, ?_⟩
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
  refine ⟨?_, hWFU, hWFN, ?_, ?_, ?_, ?_⟩
  · intro hmem
    cases (mem_append_iff K [m] n).mp hmem with
    | inl hK => exact hIndN.1 hK
    | inr hm =>
      cases hm with
      | head => exact hmn rfl
      | tail _ h2 => cases h2
  · intro f hfN hfKM
    rw [activeDesc_append_singleton, unionDesc_allFluents_sameElems DK M.desc f] at hfKM
    cases (mem_append_iff DK.sig.allFluents M.desc.sig.allFluents f).mp hfKM with
    | inl hfK => exact hDisjNK_F f hfN hfK
    | inr hfM => exact hDisjMN_F f hfM hfN
  · intro a haN haKM
    rw [activeDesc_append_singleton] at haKM
    cases (mem_append_iff DK.sig.actions M.desc.sig.actions a).mp haKM with
    | inl haK => exact hIndN.2.2.2.2.1 a haN haK
    | inr haM => exact hDisjMN_A a haM haN
  · intro r hr heq
    rw [activeDesc_append_singleton] at hr
    cases (mem_append_iff DK.dynamicLaws M.desc.dynamicLaws r).mp hr with
    | inl hrK => exact hIndN.2.2.2.2.2.1 r hrK heq
    | inr hrM =>
      have haM : Action.load n ∈ M.desc.sig.actions := heq ▸ (hWFM.2.2.1 r hrM).2.1
      exact False.elim (hIndM.2.2.2.2.1 (Action.load n) haM hLoadNInK)
  · intro sU hAdmU
    have hAdmK : isAdmissibleDesc DK sU :=
      ((lem1_independent_closure_product R K m hIndM sU sU).mp hAdmU).1
    exact hIndN.2.2.2.2.2.2 sU hAdmK

private theorem load_enabled_persists_after_indep (R : RATSystem) (K : List ModId) (m n : ModId)
    (hJI : JointlyIndependent R K m n) (s s1 : Valuation)
    (hAg : AgreeOn (activeDesc R K).sig.allFluents s1 s)
    (hEnaN : isEnabledRAT R K (Action.load n) s = true) :
    isEnabledRAT R (K ++ [m]) (Action.load n) s1 = true := by
  let DK := activeDesc R K
  let M := R.modOf m
  have hIndM := hJI.2.1
  have hWFK : WellFormedDesc DK := hIndM.2.1
  have hWFM : WellFormedDesc M.desc := hIndM.2.2.1
  have hEnaDesc := bool_and_left hEnaN
  have hLoadInK : Action.load n ∈ DK.sig.actions := (containsAct_iff _ _).mp (bool_and_left hEnaDesc)
  have hNotBlkK : isBlockedDesc DK (Action.load n) s = false := by
    have hnb := bool_and_right hEnaDesc
    cases hb : isBlockedDesc DK (Action.load n) s with
    | false => rfl
    | true => rw [hb] at hnb; exact Bool.noConfusion hnb
  have hNotActM : Action.load n ∉ M.desc.sig.actions :=
    fun hm => hIndM.2.2.2.2.1 (Action.load n) hm hLoadInK
  have hNotInKM : containsNat (K ++ [m]) n = false := by
    apply (containsNat_false_iff _ n).mpr
    intro hmem
    cases (mem_append_iff K [m] n).mp hmem with
    | inl hK => exact hJI.2.2.1.1 hK
    | inr hm => cases hm with | head => exact hJI.1 rfl | tail _ h2 => cases h2
  have hInKM : containsAct (activeDesc R (K ++ [m])).sig.actions (Action.load n) = true := by
    rw [activeDesc_append_singleton]
    exact (containsAct_iff _ _).mpr ((mem_append_iff _ _ _).mpr (Or.inl hLoadInK))
  have hNotBlkKM : isBlockedDesc (activeDesc R (K ++ [m])) (Action.load n) s1 = false := by
    rw [activeDesc_append_singleton]
    apply (any_eq_false_iff _ (unionDesc DK M.desc).nonExecLaws).mpr
    intro r hr
    cases (mem_append_iff DK.nonExecLaws M.desc.nonExecLaws r).mp hr with
    | inl hrK =>
      have hfs := (any_eq_false_iff _ DK.nonExecLaws).mp hNotBlkK r hrK
      rw [Formula.eval_congr_on_fluents r.cond s1 s (fun f hf => hAg f ((hWFK.2.2.2 r hrK).2 f hf))]
      exact hfs
    | inr hrM =>
      have hne : decide (r.act = Action.load n) = false :=
        bool_eq_false_of_not_true (fun hd => hNotActM ((of_decide_eq_true hd) ▸ (hWFM.2.2.2 r hrM).1))
      rw [hne]; rfl
  unfold isEnabledRAT isEnabledDesc
  dsimp only
  rw [hInKM, hNotBlkKM, hNotInKM]
  rfl

/-- Exact symmetric characterization of the 2-step post-image `Post_{load(m), load(n)}(<K, s>)`. -/
theorem post_load_two_characterization (R : RATSystem) (K : List ModId) (m n : ModId)
    (s : Valuation)
    (hAdm : isAdmissibleDesc (activeDesc R K) s)
    (hJI : JointlyIndependent R K m n)
    (hUniqK : UniqueClosureSpec (activeDesc R K).sig.allFluents (inClosureDesc (activeDesc R K) s))
    (hEnaM : isEnabledRAT R K (Action.load m) s = true)
    (hEnaN : isEnabledRAT R K (Action.load n) s = true)
    (hInitUnch : InitUnchanged R K m n s)
    (hNoBasK : NoBasicStaticHeads (activeDesc R K))
    (hNoBasM : NoBasicStaticHeads (R.modOf m).desc)
    (_hNoBasN : NoBasicStaticHeads (R.modOf n).desc) (w : Valuation) :
    (∃ s1, ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], s1⟩ ∧
           ratStep R ⟨K ++ [m], s1⟩ (Action.load n) ⟨(K ++ [m]) ++ [n], w⟩) ↔
    (AgreeOn (activeDesc R K).sig.allFluents w s ∧
     (∃ YM, YM ∈ (R.modOf m).initFn s ∧ inClosureDesc (R.modOf m).desc (valOfLits YM) w) ∧
     (∃ YN, YN ∈ (R.modOf n).initFn s ∧ inClosureDesc (R.modOf n).desc (valOfLits YN) w)) := by
  let DK := activeDesc R K
  let M := R.modOf m
  let N := R.modOf n
  have hIndM := hJI.2.1
  have hIndN := hJI.2.2.1
  have hWFK : WellFormedDesc DK := hIndM.2.1
  have hWFM : WellFormedDesc M.desc := hIndM.2.2.1
  have hWFN : WellFormedDesc N.desc := hIndN.2.2.1
  have hDisjMK := hIndM.2.2.2.1
  have hDisjKM : ∀ f, f ∈ DK.sig.allFluents → f ∉ M.desc.sig.allFluents := fun f hK hM => hDisjMK f hM hK
  have hDisjNK := hIndN.2.2.2.1
  have hDisjKN : ∀ f, f ∈ DK.sig.allFluents → f ∉ N.desc.sig.allFluents := fun f hK hN => hDisjNK f hN hK
  have hDisjMN := hJI.2.2.2.1
  have hLoadNInK : Action.load n ∈ DK.sig.actions :=
    (containsAct_iff _ _).mp (bool_and_left (bool_and_left hEnaN))
  have hIndN_KM : IsIndependentExt R (K ++ [m]) n := indep_lifts_over_sibling R K m n hJI hLoadNInK
  have hNoBasKM : NoBasicStaticHeads (activeDesc R (K ++ [m])) := by
    rw [activeDesc_append_singleton]
    exact noBasicStatic_union DK M.desc hDisjKM hWFK hWFM hNoBasK hNoBasM
  have hCompatKM : Signature.compatible DK.sig M.desc.sig = true := by
    unfold Signature.compatible
    rw [(listsDisjoint_iff _ _).mpr (fun f hfK hfM =>
          hDisjKM f ((mem_append_iff _ _ f).mpr (Or.inl hfK)) ((mem_append_iff _ _ f).mpr (Or.inr hfM))),
        (listsDisjoint_iff _ _).mpr (fun f hfM hfK =>
          hDisjMK f ((mem_append_iff _ _ f).mpr (Or.inl hfM)) ((mem_append_iff _ _ f).mpr (Or.inr hfK)))]
    rfl
  have hCompatKMN : Signature.compatible (activeDesc R (K ++ [m])).sig N.desc.sig = true := by
    unfold Signature.compatible
    rw [(listsDisjoint_iff _ _).mpr (fun f hfKM hfN =>
          hIndN_KM.2.2.2.1 f ((mem_append_iff _ _ f).mpr (Or.inr hfN)) ((mem_append_iff _ _ f).mpr (Or.inl hfKM))),
        (listsDisjoint_iff _ _).mpr (fun f hfN hfKM =>
          hIndN_KM.2.2.2.1 f ((mem_append_iff _ _ f).mpr (Or.inl hfN)) ((mem_append_iff _ _ f).mpr (Or.inr hfKM)))]
    rfl
  -- Decompose singleStepTheory of load(m) and load(n) directly
  have hLoadStepDecomp : ∀ (K0 : List ModId) (modId : ModId) (s0 w0 : Valuation) (Y : List Lit),
      IsIndependentExt R K0 modId →
      CompleteLitList (R.modOf modId).desc.sig.basicFluents Y →
      (IsCE (activeDesc R (K0 ++ [modId])).sig.allFluents
        (singleStepTheory R K0 s0 (Action.load modId) (K0 ++ [modId]) Y) w0 ↔
       InSucc0 R K0 s0 w0 ∧
       IsCE (R.modOf modId).desc.sig.allFluents (stateTheoryDesc (R.modOf modId).desc (valOfLits Y)) w0) := by
    intro K0 modId s0 w0 Y hInd0 hY0
    let D0 := activeDesc R K0
    let Mod0 := R.modOf modId
    have hDisj0 : ∀ f, f ∈ D0.sig.allFluents → f ∉ Mod0.desc.sig.allFluents :=
      fun f h1 h2 => hInd0.2.2.2.1 f h2 h1
    have hSameR : SameElems (singleStepTheory R K0 s0 (Action.load modId) (K0 ++ [modId]) Y)
        (succ0Theory D0 s0 ++ stateTheoryDesc Mod0.desc (valOfLits Y)) := by
      intro r
      unfold singleStepTheory succ0Theory stateTheoryDesc
      dsimp only
      rw [activeDesc_append_singleton,
          dynamicRulesRAT_nil_of_no_act D0 (unionDesc D0 Mod0.desc) s0 (Action.load modId) hInd0.2.2.2.2.2.1,
          inertiaRulesRAT_union_left D0 Mod0.desc s0, List.append_nil]
      have hstU : staticRules (unionDesc D0 Mod0.desc) = staticRules D0 ++ staticRules Mod0.desc := by
        unfold staticRules unionDesc; exact List.map_append
      rw [hstU, mem_append_iff, mem_append_iff, mem_append_iff, mem_append_iff,
          mem_append_iff, mem_append_iff, initRules_sameElems_basicFactRules hY0 r]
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
    rw [IsCE_congr_rules (unionDesc_allFluents_sameElems D0 Mod0.desc) hSameR]
    exact IsCE_append_disjoint hDisj0
      (theoryHeads_append (wf_heads_in_all D0 hInd0.2.1).1 (ordInertiaRules_heads_bodies D0 s0).1)
      (theoryHeads_append
        (basicFactRules_heads_bodies Mod0.desc.sig.basicFluents Mod0.desc.sig.allFluents
          (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) (valOfLits Y)).1
        (wf_heads_in_all Mod0.desc hInd0.2.2.1).1)
  have hBasicAgOfCE : ∀ (D0 : ActionDesc) (Yval w0 : Valuation),
      IsCE D0.sig.allFluents (stateTheoryDesc D0 Yval) w0 →
      AgreeOn D0.sig.basicFluents Yval w0 := by
    intro D0 Yval w0 hce f hfb
    have ⟨_, hno⟩ := hce.2 f ((mem_append_iff _ _ f).mpr (Or.inl hfb))
    cases h1 : Yval f with
    | true =>
      cases h2 : w0 f with
      | true => rfl
      | false =>
        have hmem : CausalRule.mk (Head.lit ⟨f, true⟩) Formula.top ∈ stateTheoryDesc D0 Yval :=
          (mem_append_iff _ _ _).mpr (Or.inl ((mem_map_iff _ _ _).mpr ⟨f, hfb, by rw [h1]⟩))
        have hc := hno _ hmem (by rw [h2]; rfl)
        exact Bool.noConfusion hc
    | false =>
      cases h2 : w0 f with
      | false => rfl
      | true =>
        have hmem : CausalRule.mk (Head.lit ⟨f, false⟩) Formula.top ∈ stateTheoryDesc D0 Yval :=
          (mem_append_iff _ _ _).mpr (Or.inl ((mem_map_iff _ _ _).mpr ⟨f, hfb, by rw [h1]⟩))
        have hc := hno _ hmem (by rw [h2]; rfl)
        exact Bool.noConfusion hc
  constructor
  · intro ⟨s1, hst1, hst2⟩
    -- Step 1: s1 agrees with s on F[K], and s1 ∈ Cl^M(YM) for some YM ∈ Init_M(s)
    have ⟨YM, hYMmem, hCE1⟩ := hst1.2.2.2.2
    rw [combinedInit_load R K m hIndM.1 s] at hYMmem
    have hYMcomp := (hIndM.2.2.2.2.2.2 s hAdm).2 YM hYMmem |>.1
    have ⟨hS0_s1, hCE_M_s1⟩ := (hLoadStepDecomp K m s s1 YM hIndM hYMcomp).mp hCE1
    have hag_s1_s : AgreeOn DK.sig.allFluents s1 s :=
      succ0_singleton_of_unique_and_noBasicStatic R K s hAdm hUniqK hNoBasK s1 hS0_s1
    have hAgBas_M_s1 : AgreeOn M.desc.sig.basicFluents (valOfLits YM) s1 :=
      hBasicAgOfCE M.desc (valOfLits YM) s1 hCE_M_s1
    -- Step 2: w ∈ Succ^0_{K∪{m}}(s1) and w ∈ Cl^N(YN) for some YN ∈ Init_N(s1) = Init_N(s)
    have ⟨YN, hYNmem, hCE2⟩ := hst2.2.2.2.2
    rw [combinedInit_load R (K ++ [m]) n hIndN_KM.1 s1, hInitUnch.2 s1 hag_s1_s] at hYNmem
    have hYNcomp := (hIndN.2.2.2.2.2.2 s hAdm).2 YN hYNmem |>.1
    have ⟨hS0_KM_w, hCE_N_w⟩ := (hLoadStepDecomp (K ++ [m]) n s1 w YN hIndN_KM hYNcomp).mp hCE2
    -- From hS0_KM_w and NoBasicStaticHeads(K ++ [m]), w ∈ Cl_{K∪{m}}(s1), which factors into Cl_K(s1) ∧ Cl^M(s1)!
    have hCl_KM_w : inClosureDesc (activeDesc R (K ++ [m])) s1 w :=
      succ0_implies_inClosure_of_noBasicStatic (activeDesc R (K ++ [m])) hNoBasKM s1 w hS0_KM_w
    have ⟨hCl_K_w, hCl_M_w⟩ := (lem1_independent_closure_product R K m hIndM s1 w).mp hCl_KM_w
    -- Since s1 agrees with s on F[K], stateTheoryDesc DK s1 = stateTheoryDesc DK s
    have hBF_K_eq : basicFactRules DK.sig.basicFluents s1 = basicFactRules DK.sig.basicFluents s := by
      unfold basicFactRules
      suffices ∀ bs : List Fluent, (∀ f, f ∈ bs → f ∈ DK.sig.allFluents) →
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, s1 f⟩) Formula.top) =
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, s f⟩) Formula.top) by
        exact this DK.sig.basicFluents (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf))
      intro bs hsub
      induction bs with
      | nil => rfl
      | cons hd tl ih =>
        show CausalRule.mk (Head.lit ⟨hd, s1 hd⟩) Formula.top :: _ =
             CausalRule.mk (Head.lit ⟨hd, s hd⟩) Formula.top :: _
        rw [hag_s1_s hd (hsub hd (List.Mem.head tl)), ih (fun f hf => hsub f (List.Mem.tail hd hf))]
    have hCl_K_w_s : inClosureDesc DK s w := by
      refine ⟨agreeOn_trans (agreeOn_symm (fun f hf => hag_s1_s f ((mem_append_iff _ _ f).mpr (Or.inl hf)))) hCl_K_w.1, ?_⟩
      have hce := hCl_K_w.2
      unfold stateTheoryDesc at hce ⊢
      rw [hBF_K_eq] at hce
      exact hce
    have hag_w_s : AgreeOn DK.sig.allFluents w s := hUniqK w s hCl_K_w_s hAdm
    -- Since s1 agrees with valOfLits YM on M's basic fluents, stateTheoryDesc M s1 = stateTheoryDesc M (valOfLits YM)
    have hBF_M_eq : basicFactRules M.desc.sig.basicFluents s1 =
        basicFactRules M.desc.sig.basicFluents (valOfLits YM) := by
      unfold basicFactRules
      suffices ∀ bs : List Fluent, (∀ f, f ∈ bs → f ∈ M.desc.sig.basicFluents) →
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, s1 f⟩) Formula.top) =
          bs.map (fun f => CausalRule.mk (Head.lit ⟨f, valOfLits YM f⟩) Formula.top) by
        exact this M.desc.sig.basicFluents (fun _ h => h)
      intro bs hsub
      induction bs with
      | nil => rfl
      | cons hd tl ih =>
        show CausalRule.mk (Head.lit ⟨hd, s1 hd⟩) Formula.top :: _ =
             CausalRule.mk (Head.lit ⟨hd, valOfLits YM hd⟩) Formula.top :: _
        rw [(hAgBas_M_s1 hd (hsub hd (List.Mem.head tl))).symm, ih (fun f hf => hsub f (List.Mem.tail hd hf))]
    have hCl_M_w_YM : inClosureDesc M.desc (valOfLits YM) w := by
      refine ⟨agreeOn_trans hAgBas_M_s1 hCl_M_w.1, ?_⟩
      have hce := hCl_M_w.2
      unfold stateTheoryDesc at hce ⊢
      rw [hBF_M_eq] at hce
      exact hce
    have hCl_N_w_YN : inClosureDesc N.desc (valOfLits YN) w :=
      ⟨hBasicAgOfCE N.desc (valOfLits YN) w hCE_N_w, hCE_N_w⟩
    exact ⟨hag_w_s, ⟨YM, hYMmem, hCl_M_w_YM⟩, ⟨YN, hYNmem, hCl_N_w_YN⟩⟩
  · intro ⟨hag_w_s, ⟨YM, hYMmem, hCl_M_w⟩, ⟨YN, hYNmem, hCl_N_w⟩⟩
    have hYMcomp := (hIndM.2.2.2.2.2.2 s hAdm).2 YM hYMmem |>.1
    have hYNcomp := (hIndN.2.2.2.2.2.2 s hAdm).2 YN hYNmem |>.1
    -- Take s1 := w! (w agrees with s on F[K], is in Cl^M(YM) on F(M), and preserves itself on step 2!)
    have hBodK : TheoryBodiesIn DK.sig.allFluents (succ0Theory DK s) :=
      theoryBodies_append (wf_heads_in_all DK hWFK).2 (ordInertiaRules_heads_bodies DK s).2
    have hCE1 : IsCE (activeDesc R (K ++ [m])).sig.allFluents
        (singleStepTheory R K s (Action.load m) (K ++ [m]) YM) w :=
      (hLoadStepDecomp K m s w YM hIndM hYMcomp).mpr
        ⟨(IsCE_congr_val hBodK (agreeOn_symm hag_w_s)).mp (self_in_Succ0 DK s hAdm), hCl_M_w.2⟩
    have hYMbas : InitInBasic (activeDesc R (K ++ [m])) YM := fun l hl => by
      rw [activeDesc_append_singleton]; exact (mem_append_iff _ _ _).mpr (Or.inr (hYMcomp.1 l hl))
    have hAdm_KM_w : isAdmissibleDesc (activeDesc R (K ++ [m])) w :=
      admissible_of_singleStep_IsCE R K (K ++ [m]) s w (Action.load m) YM
        (by rw [activeDesc_append_singleton]; exact unionDesc_basic_disjoint_defined DK M.desc hWFK hWFM hCompatKM)
        hYMbas hCE1
    have hNext1 : nextModules K (Action.load m) = K ++ [m] := by
      unfold nextModules; dsimp only; rw [(containsNat_false_iff K m).mpr hIndM.1]; rfl
    have hst1 : ratStep R ⟨K, s⟩ (Action.load m) ⟨K ++ [m], w⟩ :=
      ⟨hAdm, hAdm_KM_w, hEnaM, hNext1.symm, YM,
       by rw [combinedInit_load R K m hIndM.1 s]; exact hYMmem, hCE1⟩
    have hEnaN_KM : isEnabledRAT R (K ++ [m]) (Action.load n) w = true :=
      load_enabled_persists_after_indep R K m n hJI s w hag_w_s hEnaN
    have hCE2 : IsCE (activeDesc R ((K ++ [m]) ++ [n])).sig.allFluents
        (singleStepTheory R (K ++ [m]) w (Action.load n) ((K ++ [m]) ++ [n]) YN) w :=
      (hLoadStepDecomp (K ++ [m]) n w w YN hIndN_KM hYNcomp).mpr
        ⟨self_in_Succ0 (activeDesc R (K ++ [m])) w hAdm_KM_w, hCl_N_w.2⟩
    have hYNbas : InitInBasic (activeDesc R ((K ++ [m]) ++ [n])) YN := fun l hl => by
      rw [activeDesc_append_singleton]; exact (mem_append_iff _ _ _).mpr (Or.inr (hYNcomp.1 l hl))
    have hAdm_KMN_w : isAdmissibleDesc (activeDesc R ((K ++ [m]) ++ [n])) w :=
      admissible_of_singleStep_IsCE R (K ++ [m]) ((K ++ [m]) ++ [n]) w w (Action.load n) YN
        (by rw [activeDesc_append_singleton]
            exact unionDesc_basic_disjoint_defined (activeDesc R (K ++ [m])) N.desc hIndN_KM.2.1 hWFN hCompatKMN)
        hYNbas hCE2
    have hNext2 : nextModules (K ++ [m]) (Action.load n) = (K ++ [m]) ++ [n] := by
      unfold nextModules; dsimp only; rw [(containsNat_false_iff (K ++ [m]) n).mpr hIndN_KM.1]; rfl
    have hst2 : ratStep R ⟨K ++ [m], w⟩ (Action.load n) ⟨(K ++ [m]) ++ [n], w⟩ :=
      ⟨hAdm_KM_w, hAdm_KMN_w, hEnaN_KM, hNext2.symm, YN,
       by rw [combinedInit_load R (K ++ [m]) n hIndN_KM.1 w, hInitUnch.2 w hag_w_s]; exact hYNmem, hCE2⟩
    exact ⟨w, hst1, hst2⟩

/-- **T5 (Theorem 3 — Load-Order Commutativity & Nonemptiness):**
    For jointly independent `m, n` over `K` satisfying Hypotheses (i)–(iv),
    `Post_{load(m), load(n)}(C) = Post_{load(n), load(m)}(C) ≠ ∅`. -/
theorem thm3_load_order_commutativity (R : RATSystem) (K : List ModId) (m n : ModId)
    (s : Valuation)
    (hAdm : isAdmissibleDesc (activeDesc R K) s)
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
            ratStep R ⟨K ++ [m], s1⟩ (Action.load n) ⟨(K ++ [m]) ++ [n], w⟩) := by
  have hMN := post_load_two_characterization R K m n s hAdm hJI hUniqK hEnaM hEnaN hInitUnch hNoBasK hNoBasM hNoBasN
  have hNM := post_load_two_characterization R K n m s hAdm (jointlyIndependent_symm hJI)
    hUniqK hEnaN hEnaM (initUnchanged_symm hInitUnch) hNoBasK hNoBasN hNoBasM
  constructor
  · intro w
    rw [hMN w, hNM w]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨h1, h2, h3⟩⟩
  · -- Construct explicit nonempty witness `w := overrideOn F_N (overrideOn F_M s sM) sN`
    let DK := activeDesc R K
    let M := R.modOf m
    let N := R.modOf n
    have ⟨YM, hYMmem⟩ := (hJI.2.1.2.2.2.2.2.2 s hAdm).1
    have ⟨_, ⟨sM, hsMCl⟩⟩ := (hJI.2.1.2.2.2.2.2.2 s hAdm).2 YM hYMmem
    have ⟨YN, hYNmem⟩ := (hJI.2.2.1.2.2.2.2.2.2 s hAdm).1
    have ⟨_, ⟨sN, hsNCl⟩⟩ := (hJI.2.2.1.2.2.2.2.2.2 s hAdm).2 YN hYNmem
    let w := overrideOn N.desc.sig.allFluents (overrideOn M.desc.sig.allFluents s sM) sN
    have hDisjMK := hJI.2.1.2.2.2.1
    have hDisjNK := hJI.2.2.1.2.2.2.1
    have hDisjMN := hJI.2.2.2.1
    have hagK : AgreeOn DK.sig.allFluents w s := by
      intro f hfK
      have hfNotN : f ∉ N.desc.sig.allFluents := fun hN => hDisjNK f hN hfK
      have hfNotM : f ∉ M.desc.sig.allFluents := fun hM => hDisjMK f hM hfK
      change overrideOn N.desc.sig.allFluents (overrideOn M.desc.sig.allFluents s sM) sN f = s f
      rw [overrideOn_not_mem _ _ _ hfNotN, overrideOn_not_mem _ _ _ hfNotM]
    have hagM : AgreeOn M.desc.sig.allFluents w sM := by
      intro f hfM
      have hfNotN : f ∉ N.desc.sig.allFluents := hDisjMN f hfM
      change overrideOn N.desc.sig.allFluents (overrideOn M.desc.sig.allFluents s sM) sN f = sM f
      rw [overrideOn_not_mem _ _ _ hfNotN, overrideOn_mem _ _ _ hfM]
    have hagN : AgreeOn N.desc.sig.allFluents w sN := fun f hfN =>
      overrideOn_mem _ _ _ hfN
    have hBodM : TheoryBodiesIn M.desc.sig.allFluents (stateTheoryDesc M.desc (valOfLits YM)) :=
      theoryBodies_append
        (basicFactRules_heads_bodies M.desc.sig.basicFluents M.desc.sig.allFluents
          (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) (valOfLits YM)).2
        (wf_heads_in_all M.desc hJI.2.1.2.2.1).2
    have hBodN : TheoryBodiesIn N.desc.sig.allFluents (stateTheoryDesc N.desc (valOfLits YN)) :=
      theoryBodies_append
        (basicFactRules_heads_bodies N.desc.sig.basicFluents N.desc.sig.allFluents
          (fun f hf => (mem_append_iff _ _ f).mpr (Or.inl hf)) (valOfLits YN)).2
        (wf_heads_in_all N.desc hJI.2.2.1.2.2.1).2
    refine ⟨w, (hMN w).mpr ⟨hagK, ?_, ?_⟩⟩
    · refine ⟨YM, hYMmem, ?_, (IsCE_congr_val hBodM (agreeOn_symm hagM)).mp hsMCl.2⟩
      exact agreeOn_trans hsMCl.1 (agreeOn_symm (fun f hf => hagM f ((mem_append_iff _ _ f).mpr (Or.inl hf))))
    · refine ⟨YN, hYNmem, ?_, (IsCE_congr_val hBodN (agreeOn_symm hagN)).mp hsNCl.2⟩
      exact agreeOn_trans hsNCl.1 (agreeOn_symm (fun f hf => hagN f ((mem_append_iff _ _ f).mpr (Or.inl hf))))

/-- **T5 Tier-1 Spec Certification:** Theorem 3 directly satisfies Tier-1 `LoadOrderCommutesSpec`
    over the full post-load fluent domain `F[(K ++ [m]) ++ [n]]`. -/
theorem thm3_satisfies_spec (R : RATSystem) (K : List ModId) (m n : ModId)
    (s : Valuation)
    (hAdm : isAdmissibleDesc (activeDesc R K) s)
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
                      ratStep R ⟨K ++ [n], s2⟩ (Action.load m) ⟨(K ++ [n]) ++ [m], w⟩) := by
  have ⟨hIff, hNonemp⟩ := thm3_load_order_commutativity R K m n s
    hAdm hJI hUniqK hEnaM hEnaN hInitUnch hNoBasK hNoBasM hNoBasN
  refine ⟨fun w => ⟨fun ⟨w', hmn, hag⟩ => ⟨w', (hIff w').mp hmn, hag⟩,
                    fun ⟨w', hnm, hag⟩ => ⟨w', (hIff w').mpr hnm, hag⟩⟩,
          hNonemp⟩

/-! ### T5 Sharpness Witnesses (Section 5.5): Witness A (Hyp. iv) & Witness B (Unload-Reload) -/

/-- **Sec. 5.5 Witness A:** Empty core, module `0` (`M`) introduces basic `x = 0` with static law
    `caused x if x` (violating Hyp. iv!) and `Init_M = {{¬x}}`; module `1` (`N`) introduces
    basic `y = 1` with no laws and `Init_N = {{¬y}}`. -/
def t5WitnessASystem : RATSystem :=
  { modules := [0, 1]
    core :=
      { sig :=
          { basicFluents := []
            definedFluents := []
            actions := [Action.load 0, Action.unload 0, Action.load 1, Action.unload 1] }
        staticLaws := []
        dynamicLaws := []
        nonExecLaws := [] }
    modOf := fun m =>
      if m == 0 then
        { id := 0
          desc :=
            { sig := { basicFluents := [0], definedFluents := [], actions := [] }
              staticLaws := [⟨Head.lit ⟨0, true⟩, Formula.atom 0⟩]
              dynamicLaws := []
              nonExecLaws := [] }
          initFn := fun _ => [[⟨0, false⟩]] }
      else
        { id := 1
          desc :=
            { sig := { basicFluents := [1], definedFluents := [], actions := [] }
              staticLaws := []
              dynamicLaws := []
              nonExecLaws := [] }
          initFn := fun _ => [[⟨1, false⟩]] } }

/-- **T5 Sharpness Witness A (Sec. 5.5):** Dropping Hypothesis (iv) allows `{x = true, y = false}`
    under `load(M); load(N)` while making it unreachable under `load(N); load(M)`. -/
theorem t5_witnessA_missing_hyp4_noncommutativity :
    let wTarget : Valuation := fun f => decide (f = 0)
    (∃ s1, ratStep t5WitnessASystem ⟨[], fun _ => false⟩ (Action.load 0) ⟨[0], s1⟩ ∧
           ratStep t5WitnessASystem ⟨[0], s1⟩ (Action.load 1) ⟨[0, 1], wTarget⟩) ∧
    (∀ s2, ¬ (ratStep t5WitnessASystem ⟨[], fun _ => false⟩ (Action.load 1) ⟨[1], s2⟩ ∧
              ratStep t5WitnessASystem ⟨[1], s2⟩ (Action.load 0) ⟨[1, 0], wTarget⟩)) := by
  let wTarget : Valuation := fun f => decide (f = 0)
  constructor
  · refine ⟨fun _ => false, ?_, ?_⟩
    · refine ⟨(isAdmissibleDescBool_iff _ _).mp (by decide),
              (isAdmissibleDescBool_iff _ _).mp (by decide),
              rfl, rfl, [⟨0, false⟩], List.Mem.head [], (isCE_iff_IsCE _ _ _).mp (by decide)⟩
    · refine ⟨(isAdmissibleDescBool_iff _ _).mp (by decide),
              (isAdmissibleDescBool_iff _ _).mp (by decide),
              rfl, rfl, [⟨1, false⟩], List.Mem.head [], (isCE_iff_IsCE _ _ _).mp (by decide)⟩
  · intro s2 ⟨_, hst2⟩
    have ⟨Y, hYmem, hCE⟩ := hst2.2.2.2.2
    have hYeq : Y = [⟨0, false⟩] := by
      cases hYmem with
      | head => rfl
      | tail _ hm => cases hm
    subst Y
    have ⟨_, hno⟩ := hCE.2 0 (List.Mem.tail 1 (List.Mem.head []))
    have hInitMem : CausalRule.mk (Head.lit ⟨0, false⟩) Formula.top ∈
        singleStepTheory t5WitnessASystem [1] s2 (Action.load 0) [1, 0] [⟨0, false⟩] := by
      unfold singleStepTheory initRules
      exact (mem_append_iff _ _ _).mpr (Or.inr (List.Mem.head []))
    have hcontra := hno _ hInitMem rfl
    exact Bool.noConfusion hcontra

/-- **Sec. 5.5 Witness B:** Unload-reload non-restoration (`connected = 0`, `connect = ord 0`,
    `Init_M = {{¬connected}}`). -/
def t5WitnessBSystem : RATSystem :=
  { modules := [0]
    core :=
      { sig := { basicFluents := [], definedFluents := [], actions := [Action.load 0, Action.unload 0] }
        staticLaws := []
        dynamicLaws := []
        nonExecLaws := [] }
    modOf := fun _ =>
      { id := 0
        desc :=
          { sig := { basicFluents := [0], definedFluents := [], actions := [Action.ord 0] }
            staticLaws := []
            dynamicLaws := [⟨⟨0, true⟩, Formula.top, Action.ord 0, Formula.top⟩]
            nonExecLaws := [] }
        initFn := fun _ => [[⟨0, false⟩]] } }

/-- **T5 Sharpness Witness B (Sec. 5.5):** Unloading and reloading resets `connected` to `false`
    and never restores the pre-unload private state `{connected = true}`. -/
theorem t5_witnessB_unload_reload_non_restoration :
    ratStep t5WitnessBSystem ⟨[0], fun _ => true⟩ (Action.unload 0) ⟨[], fun _ => false⟩ ∧
    ratStep t5WitnessBSystem ⟨[], fun _ => false⟩ (Action.load 0) ⟨[0], fun _ => false⟩ ∧
    ∀ s1 s2,
      ratStep t5WitnessBSystem ⟨[0], fun _ => true⟩ (Action.unload 0) ⟨[], s1⟩ →
      ratStep t5WitnessBSystem ⟨[], s1⟩ (Action.load 0) ⟨[0], s2⟩ →
      s2 0 = false ∧ s2 0 ≠ (fun _ => true) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(isAdmissibleDescBool_iff _ _).mp (by decide),
            (isAdmissibleDescBool_iff _ _).mp (by decide),
            rfl, rfl, [], List.Mem.head [], (isCE_iff_IsCE _ _ _).mp (by decide)⟩
  · refine ⟨(isAdmissibleDescBool_iff _ _).mp (by decide),
            (isAdmissibleDescBool_iff _ _).mp (by decide),
            rfl, rfl, [⟨0, false⟩], List.Mem.head [], (isCE_iff_IsCE _ _ _).mp (by decide)⟩
  · intro s1 s2 _ hst2
    have ⟨Y, hYmem, hCE⟩ := hst2.2.2.2.2
    have hYeq : Y = [⟨0, false⟩] := by
      cases hYmem with | head => rfl | tail _ hm => cases hm
    subst Y
    have ⟨_, hno⟩ := hCE.2 0 (List.Mem.head [])
    have hInitMem : CausalRule.mk (Head.lit ⟨0, false⟩) Formula.top ∈
        singleStepTheory t5WitnessBSystem [] s1 (Action.load 0) [0] [⟨0, false⟩] := by
      unfold singleStepTheory initRules
      exact (mem_append_iff _ _ _).mpr (Or.inr (List.Mem.head []))
    cases hs2 : s2 0 with
    | false => exact ⟨rfl, fun h => Bool.noConfusion h⟩
    | true =>
      have hc := hno _ hInitMem (by dsimp only; rw [hs2]; rfl)
      exact Bool.noConfusion hc

end ActionCert.Commutativity
