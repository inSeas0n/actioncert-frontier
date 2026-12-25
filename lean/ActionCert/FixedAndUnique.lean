/-
  ActionCert.FixedAndUnique — T1 (Prop. 1, Cor. 1) & T2 (Props. 2-3 + Constructive Evaluator)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Formalizes Sections 5.1 and 5.2 of Jianmin Ji (arXiv:2611.12300):
  - T1 (Prop. 1): For non-reconfiguring `a = Action.ord aid`, `<K, s> →_RAT^a <K', s'>` iff
    `K' = K ∧ s →_{D[K]}^a s'`.
  - T1 (Cor. 1): Inductive multi-step trace lift over arbitrary finite non-reconfiguring sequences.
  - T1 Sharpness: Reconfiguring `load(m)` breaks fixed-`K` equivalence (`K' ≠ K`).
  - T2 (Prop. 2): Acyclic static dependency ordering on `F^d[K]` implies `|Cl_K(X)| <= 1`.
  - T2 (Prop. 3): Singleton initializer + acyclic total fluent ordering yields a constructive
    evaluator `evalAcyclicStep` with proved completeness (`prop3_evalAcyclicStep_complete`)
    and successor uniqueness `|Succ_K(s, a)| <= 1` (`prop3_acyclic_unique_successor`).
  - T2 Sharpness: Cyclic static dependency `g1 ⇔ g2` admits 2 distinct causally explained states.
-/
import ActionCert.Semantics

namespace ActionCert.FixedAndUnique

open ConstellationCore
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open ActionCert.Spec
open ActionCert.Syntax
open ActionCert.Semantics

/-! ### Helper Lemmas for T1 (Fixed-Module Equivalence) -/

theorem newModules_self_nil (K : List ModId) : newModules K K = [] := by
  unfold newModules
  suffices ∀ xs : List ModId, (∀ m, m ∈ xs → m ∈ K) →
      xs.filter (fun m => !(containsNat K m)) = [] by
    exact this K (fun _ h => h)
  intro xs hsub
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : containsNat K hd = true := (containsNat_iff K hd).mpr (hsub hd (List.Mem.head tl))
    unfold List.filter
    rw [hhd]
    exact ih (fun m hm => hsub m (List.Mem.tail hd hm))

theorem combinedInit_self (R : RATSystem) (K : List ModId) (s : Valuation) :
    combinedInit R K K s = [[]] := by
  unfold combinedInit
  rw [newModules_self_nil]
  rfl

theorem inertiaRulesRAT_self (D : ActionDesc) (s : Valuation) :
    inertiaRulesRAT D D s = ordInertiaRules D s := by
  unfold inertiaRulesRAT ordInertiaRules
  suffices ∀ bs : List Fluent, (∀ f, f ∈ bs → f ∈ D.sig.basicFluents) →
      bs.filter (fun f => containsNat D.sig.basicFluents f) = bs by
    rw [this D.sig.basicFluents (fun _ h => h)]
  intro bs hsub
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : containsNat D.sig.basicFluents hd = true :=
      (containsNat_iff D.sig.basicFluents hd).mpr (hsub hd (List.Mem.head tl))
    unfold List.filter
    rw [hhd]
    exact congrArg (List.cons hd) (ih (fun f hf => hsub f (List.Mem.tail hd hf)))

theorem dynamicRulesRAT_self_of_wf (D : ActionDesc) (hWF : WellFormedDesc D)
    (s : Valuation) (a : Action) :
    dynamicRulesRAT D D s a = ordDynamicRules D s a := by
  unfold dynamicRulesRAT ordDynamicRules
  have hdynWF := hWF.2.2.1
  suffices ∀ laws : List DynamicLaw,
      (∀ r, r ∈ laws → r.head.fluent ∈ D.sig.basicFluents ∧
        ∀ f, f ∈ r.ifCond.fluents → f ∈ D.sig.allFluents) →
      laws.filter (fun r => decide (r.act = a) && r.afterCond.eval s && targetApplicable D r) =
      laws.filter (fun r => decide (r.act = a) && r.afterCond.eval s) by
    rw [this D.dynamicLaws (fun r hr => ⟨(hdynWF r hr).1, (hdynWF r hr).2.2.1⟩)]
  intro laws hsub
  induction laws with
  | nil => rfl
  | cons hd tl ih =>
    have ⟨hhb, hif⟩ := hsub hd (List.Mem.head tl)
    have hta : targetApplicable D hd = true := by
      unfold targetApplicable
      rw [(containsNat_iff D.sig.basicFluents hd.head.fluent).mpr hhb,
          (listSubset_iff hd.ifCond.fluents D.sig.allFluents).mpr hif]
      rfl
    have htl := ih (fun r hr => hsub r (List.Mem.tail hd hr))
    unfold List.filter
    rw [hta]
    cases (decide (hd.act = a) && hd.afterCond.eval s) with
    | true => exact congrArg (List.cons hd) htl
    | false => exact htl

theorem singleStepTheory_self_eq_ord (R : RATSystem) (K : List ModId)
    (hWF : WellFormedDesc (activeDesc R K)) (s : Valuation) (a : Action) :
    singleStepTheory R K s a K [] = ordStepTheory (activeDesc R K) s a := by
  unfold singleStepTheory ordStepTheory initRules
  dsimp only
  rw [dynamicRulesRAT_self_of_wf (activeDesc R K) hWF s a,
      inertiaRulesRAT_self (activeDesc R K) s]
  exact List.append_nil _

/-! ### T1: Proposition 1 & Corollary 1 (Section 5.1) -/

/-- **T1 (Proposition 1):** For a non-reconfiguring ground action `a = Action.ord aid`,
    `<K, s> →_RAT^a <K', s'>` iff `K' = K` and `s →_{D[K]}^a s'`. -/
theorem prop1_fixed_module_equiv (R : RATSystem) (K K' : List ModId)
    (hWF : WellFormedDesc (activeDesc R K))
    (s s' : Valuation) (aid : ActionId) :
    ratStep R ⟨K, s⟩ (Action.ord aid) ⟨K', s'⟩ ↔
    (K' = K ∧ ordTransition (activeDesc R K) s (Action.ord aid) s') := by
  unfold ratStep ordTransition ratAdmissible
  constructor
  · intro ⟨hadm1, hadm2, hena, hnext, Y, hYmem, hce⟩
    have hKeq : K' = K := hnext
    subst K'
    have henaOrd : isEnabledDesc (activeDesc R K) (Action.ord aid) s = true :=
      bool_and_left hena
    rw [combinedInit_self] at hYmem
    have hYnil : Y = [] := by
      cases hYmem with
      | head => rfl
      | tail _ hm => cases hm
    subst Y
    rw [singleStepTheory_self_eq_ord R K hWF s (Action.ord aid)] at hce
    exact ⟨rfl, hadm1, hadm2, henaOrd, hce⟩
  · intro ⟨hKeq, hadm1, hadm2, henaOrd, hce⟩
    subst K'
    refine ⟨hadm1, hadm2, ?_, rfl, [], ?_, ?_⟩
    · unfold isEnabledRAT
      rw [henaOrd]
      rfl
    · rw [combinedInit_self]
      exact List.Mem.head []
    · rw [singleStepTheory_self_eq_ord R K hWF s (Action.ord aid)]
      exact hce

/-- T1 satisfies the Tier-1 normative `FixedModuleEquivSpec` contract. -/
theorem prop1_satisfies_spec (R : RATSystem)
    (hWF : ∀ K, WellFormedDesc (activeDesc R K)) (aid : ActionId) :
    FixedModuleEquivSpec RATConfig.active RATConfig.state
      (ratStep R) (fun K => ordTransition (activeDesc R K)) (Action.ord aid) := by
  intro c1 c2
  cases c1 with
  | mk K s =>
    cases c2 with
    | mk K' s' =>
      exact prop1_fixed_module_equiv R K K' (hWF K) s s' aid

/-- **T1 (Corollary 1):** Inductive lift to arbitrary finite non-reconfiguring action sequences. -/
theorem cor1_fixed_module_trace_equiv (R : RATSystem) (K : List ModId)
    (hWF : WellFormedDesc (activeDesc R K))
    (α : List Action) (hNoReconf : ∀ a, a ∈ α → a.isReconf = false) :
    ∀ (s s' : Valuation) (K' : List ModId),
      ratExec R ⟨K, s⟩ α ⟨K', s'⟩ ↔ (K' = K ∧ ordExec (activeDesc R K) s α s') := by
  induction α with
  | nil =>
    intro s s' K'
    constructor
    · intro hex
      cases hex with
      | nil hadm => exact ⟨rfl, ordExec.nil hadm⟩
    · intro ⟨hKeq, hex⟩
      subst hKeq
      cases hex with
      | nil hadm => exact ratExec.nil hadm
  | cons a tl ih =>
    intro s s' K'
    have haNr : a.isReconf = false := hNoReconf a (List.Mem.head tl)
    have htlNr : ∀ b, b ∈ tl → b.isReconf = false :=
      fun b hb => hNoReconf b (List.Mem.tail a hb)
    cases a with
    | load _ => exact Bool.noConfusion haNr
    | unload _ => exact Bool.noConfusion haNr
    | ord aid =>
      constructor
      · intro hex
        cases hex with
        | cons hst hrest =>
          rename_i c2
          cases c2 with
          | mk K2 s2 =>
            have ⟨hK2, hord1⟩ := (prop1_fixed_module_equiv R K K2 hWF s s2 aid).mp hst
            subst hK2
            have ⟨hK', hordRest⟩ := (ih htlNr s2 s' K').mp hrest
            exact ⟨hK', ordExec.cons hord1 hordRest⟩
      · intro ⟨hKeq, hex⟩
        subst K'
        cases hex with
        | cons hord1 hordRest =>
          rename_i s2
          have hst := (prop1_fixed_module_equiv R K K hWF s s2 aid).mpr ⟨rfl, hord1⟩
          have hrest := (ih htlNr s2 s' K).mpr ⟨rfl, hordRest⟩
          exact ratExec.cons hst hrest

/-- **T1 Sharpness Witness:** A reconfiguring action `load 0` mutates `K' = [0] ≠ []`,
    breaking fixed-`K` equivalence. -/
theorem t1_reconf_breaks_fixed_K_witness :
    nextModules [] (Action.load 0) ≠ [] := by
  decide

/-! ### List Indexing & Pairwise-Distinct Helpers (`ConstellationCore.PairwiseWitness`) -/

theorem mem_take_iff {α : Type} :
    ∀ (n : Nat) (xs : List α) (x : α),
      x ∈ xs.take n ↔ ∃ (j : Nat) (hj : j < xs.length), j < n ∧ xs[j] = x
  | 0, _, _ =>
    ⟨(fun h => by cases h), (fun ⟨_, _, hlt, _⟩ => False.elim (Nat.not_lt_zero _ hlt))⟩
  | _ + 1, [], _ =>
    ⟨(fun h => by cases h), (fun ⟨_, hj, _, _⟩ => False.elim (Nat.not_lt_zero _ hj))⟩
  | n + 1, hd :: tl, x => by
    show x ∈ hd :: tl.take n ↔ _
    constructor
    · intro h
      cases h with
      | head => exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl⟩
      | tail _ htl =>
        match (mem_take_iff n tl x).mp htl with
        | ⟨j, hj, hjn, hxj⟩ =>
          exact ⟨j + 1, Nat.succ_lt_succ hj, Nat.succ_lt_succ hjn, hxj⟩
    · intro ⟨j, hj, hjn, hxj⟩
      cases j with
      | zero => rw [← hxj]; exact List.Mem.head _
      | succ k =>
        exact List.Mem.tail hd ((mem_take_iff n tl x).mpr
          ⟨k, Nat.lt_of_succ_lt_succ hj, Nat.lt_of_succ_lt_succ hjn, hxj⟩)

theorem mem_iff_exists_getElem {α : Type} :
    ∀ (xs : List α) (x : α), x ∈ xs ↔ ∃ (i : Nat) (hi : i < xs.length), xs[i] = x
  | [], _ =>
    ⟨(fun h => by cases h), (fun ⟨_, hi, _⟩ => False.elim (Nat.not_lt_zero _ hi))⟩
  | hd :: tl, x => by
    constructor
    · intro h
      cases h with
      | head => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      | tail _ htl =>
        match (mem_iff_exists_getElem tl x).mp htl with
        | ⟨i, hi, hxi⟩ => exact ⟨i + 1, Nat.succ_lt_succ hi, hxi⟩
    · intro ⟨i, hi, hxi⟩
      cases i with
      | zero => rw [← hxi]; exact List.Mem.head tl
      | succ k =>
        exact List.Mem.tail hd ((mem_iff_exists_getElem tl x).mpr
          ⟨k, Nat.lt_of_succ_lt_succ hi, hxi⟩)

/-- Pairwise distinctness of a `List Fluent` via `ConstellationCore.PairwiseWitness.checkAllNatPairs`. -/
def checkNoDupFluents (xs : List Fluent) : Bool :=
  checkAllNatPairs (fun a b => !(decide (a = b))) xs

def NoDupFluents (xs : List Fluent) : Prop :=
  ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i] ≠ xs[j]

theorem checkNoDupFluents_sound (xs : List Fluent) (h : checkNoDupFluents xs = true) :
    NoDupFluents xs := by
  intro i j hi hj hij heq
  have hp := checkAllNatPairs_sound (fun a b => !(decide (a = b))) xs h i j hi hj hij
  rw [heq, decide_eq_true rfl] at hp
  exact Bool.noConfusion hp

theorem not_mem_take_of_noDup {ord : List Fluent} (hnd : NoDupFluents ord)
    {k : Nat} (hk : k < ord.length) : ord[k] ∉ ord.take k := by
  intro hmem
  match (mem_take_iff k ord ord[k]).mp hmem with
  | ⟨j, hj, hjk, hjeq⟩ => exact hnd j k hj hk hjk hjeq

/-! ### T2: Proposition 2 (Acyclic Static Dependency -> `|Cl_K(X)| <= 1`, Section 5.2) -/

/-- Acyclic topological ordering of defined fluents `ord` for static laws of `D` (Prop. 2). -/
def IsAcyclicStaticOrder (D : ActionDesc) (ord : List Fluent) : Prop :=
  SameElems ord D.sig.definedFluents ∧
  (∀ f, f ∈ D.sig.basicFluents → f ∉ D.sig.definedFluents) ∧
  (∀ (i : Nat) (hi : i < ord.length), ∀ r, r ∈ D.staticLaws →
    ∀ l, r.head = Head.lit l → l.fluent = ord[i] →
    ∀ f, f ∈ r.cond.fluents → f ∈ D.sig.basicFluents ∨ f ∈ ord.take i)

/-- **T2 (Proposition 2):** If the static dependency graph `G_K` admits an acyclic ordering `ord`
    of `F^d[K]`, then `|Cl_K(X)| <= 1` for every complete basic assignment `X`. -/
theorem prop2_acyclic_closure_unique (D : ActionDesc) (ord : List Fluent)
    (hAcy : IsAcyclicStaticOrder D ord) (X : Valuation) :
    UniqueClosureSpec D.sig.allFluents (inClosureDesc D X) := by
  intro s1 s2 ⟨hX1, hCE1⟩ ⟨hX2, hCE2⟩
  have hBas : AgreeOn D.sig.basicFluents s1 s2 :=
    agreeOn_trans (agreeOn_symm hX1) hX2
  have hOrd : ∀ (n : Nat) (j : Nat) (hj : j < ord.length), j < n → s1 ord[j] = s2 ord[j] := by
    intro n
    induction n with
    | zero =>
      intro j _ hlt
      exact False.elim (Nat.not_lt_zero _ hlt)
    | succ k ih =>
      intro j hj hlt
      have hfd : ord[j] ∈ D.sig.definedFluents :=
        (hAcy.1 ord[j]).mp ((mem_iff_exists_getElem ord ord[j]).mpr ⟨j, hj, rfl⟩)
      have hallj : ord[j] ∈ D.sig.allFluents :=
        (mem_append_iff _ _ _).mpr (Or.inr hfd)
      have hnotb : ord[j] ∉ D.sig.basicFluents := fun hfb => hAcy.2.1 ord[j] hfb hfd
      have hEvalEq : ∀ r, r ∈ D.staticLaws → ∀ l, r.head = Head.lit l → l.fluent = ord[j] →
          r.cond.eval s1 = r.cond.eval s2 := by
        intro r hr l hrl hlf
        apply Formula.eval_congr_on_fluents
        intro f hf
        cases hAcy.2.2 j hj r hr l hrl hlf f hf with
        | inl hfb => exact hBas f hfb
        | inr hft =>
          match (mem_take_iff j ord f).mp hft with
          | ⟨m, hm, hmj, hmf⟩ =>
            rw [← hmf]
            exact ih m hm (Nat.lt_of_lt_of_le hmj (Nat.le_of_lt_succ hlt))
      have ⟨⟨r, hr, hh, hb⟩, _⟩ := hCE1.2 ord[j] hallj
      have ⟨_, hno2⟩ := hCE2.2 ord[j] hallj
      have hrst : r ∈ staticRules D := by
        cases (mem_append_iff (basicFactRules D.sig.basicFluents X) (staticRules D) r).mp hr with
        | inr hst => exact hst
        | inl hbf =>
          match (mem_map_iff _ _ r).mp hbf with
          | ⟨g, hgb, hreq⟩ =>
            rw [← hreq] at hh
            have hgf : g = ord[j] := congrArg Lit.fluent (Head.lit.inj hh)
            exact False.elim (hnotb (hgf ▸ hgb))
      match (mem_map_iff _ D.staticLaws r).mp hrst with
      | ⟨law, hlaw, hlawEq⟩ =>
        have hlawHead : law.head = Head.lit ⟨ord[j], s1 ord[j]⟩ := by
          rw [← hlawEq] at hh; exact hh
        have hlawBody1 : law.cond.eval s1 = true := by
          rw [← hlawEq] at hb; exact hb
        have hlawBody2 : law.cond.eval s2 = true := by
          rw [← hEvalEq law hlaw ⟨ord[j], s1 ord[j]⟩ hlawHead rfl]
          exact hlawBody1
        cases hs1 : s1 ord[j] with
        | true =>
          cases hs2 : s2 ord[j] with
          | true => rfl
          | false =>
            have hh' : r.head = Head.lit ⟨ord[j], true⟩ := by rw [hs1] at hh; exact hh
            have hcontra := hno2 r hr (by rw [hs2]; exact hh')
            rw [← hlawEq] at hcontra
            rw [hcontra] at hlawBody2
            exact Bool.noConfusion hlawBody2
        | false =>
          cases hs2 : s2 ord[j] with
          | false => rfl
          | true =>
            have hh' : r.head = Head.lit ⟨ord[j], false⟩ := by rw [hs1] at hh; exact hh
            have hcontra := hno2 r hr (by rw [hs2]; exact hh')
            rw [← hlawEq] at hcontra
            rw [hcontra] at hlawBody2
            exact Bool.noConfusion hlawBody2
  intro f hf
  cases (mem_append_iff D.sig.basicFluents D.sig.definedFluents f).mp hf with
  | inl hfb => exact hBas f hfb
  | inr hfd =>
    match (mem_iff_exists_getElem ord f).mp ((hAcy.1 f).mpr hfd) with
    | ⟨j, hj, hfj⟩ =>
      rw [← hfj]
      exact hOrd ord.length j hj hj

/-! ### T2: Proposition 3 (Constructive Unique Successor Evaluator `evalAcyclicStep`, Section 5.2) -/

def setVal (v : Valuation) (f : Fluent) (b : Bool) : Valuation :=
  fun x => if decide (x = f) then b else v x

theorem setVal_self (v : Valuation) (f : Fluent) (b : Bool) :
    setVal v f b f = b := by
  unfold setVal
  rw [decide_eq_true rfl]
  rfl

theorem setVal_ne (v : Valuation) {f x : Fluent} (hne : x ≠ f) (b : Bool) :
    setVal v f b x = v x := by
  unfold setVal
  have hf : decide (x = f) = false := bool_eq_false_of_not_true (fun ht => hne (of_decide_eq_true ht))
  rw [hf]
  rfl

/-- Direct causes `H_i` on fluent `f` from `rules = Static(K') ∪ Dynamic(K,s,a,K')` and `Y`. -/
def headCauses (rules : CausalTheory) (Y : List Lit) (v : Valuation) (f : Fluent) : Bool × Bool :=
  let pos := reductHasLit rules v ⟨f, true⟩ || Y.any (fun l => decide (l = ⟨f, true⟩))
  let neg := reductHasLit rules v ⟨f, false⟩ || Y.any (fun l => decide (l = ⟨f, false⟩))
  (pos, neg)

/-- One constructive assignment step of Proposition 3 for fluent `f`. -/
def assignNextFluent (rules : CausalTheory) (Y : List Lit) (retainedBasic : List Fluent)
    (s v : Valuation) (f : Fluent) : Option Valuation :=
  match headCauses rules Y v f with
  | (true, true) => none
  | (true, false) => some (setVal v f true)
  | (false, true) => some (setVal v f false)
  | (false, false) =>
    if containsNat retainedBasic f then some (setVal v f (s f)) else none

/-- Sequential prefix evaluator assigning `ord[0], ..., ord[k-1]`. -/
def evalAcyclicList (rules : CausalTheory) (Y : List Lit) (retainedBasic : List Fluent)
    (s : Valuation) (v0 : Valuation) : List Fluent → Option Valuation
  | [] => some v0
  | f :: rest =>
    match assignNextFluent rules Y retainedBasic s v0 f with
    | none => none
    | some v1 => evalAcyclicList rules Y retainedBasic s v1 rest

/-- Complete Proposition 3 constructive unique successor evaluator (`evalAcyclicStep`). -/
def evalAcyclicStep (R : RATSystem) (K : List ModId) (s : Valuation)
    (a : Action) (K' : List ModId) (Y : List Lit) (ord : List Fluent) : Option Valuation :=
  let D := activeDesc R K
  let D' := activeDesc R K'
  let rules := staticRules D' ++ dynamicRulesRAT D D' s a
  let retainedBasic := D.sig.basicFluents.filter (fun f => containsNat D'.sig.basicFluents f)
  match evalAcyclicList rules Y retainedBasic s (fun _ => false) ord with
  | none => none
  | some vf => if reductHasBot rules vf then none else some vf

/-- Acyclic total fluent ordering condition of Proposition 3(ii). -/
def IsAcyclicStepOrder (rules : CausalTheory) (dom ord : List Fluent) : Prop :=
  NoDupFluents ord ∧
  SameElems ord dom ∧
  TheoryBodiesIn dom rules ∧
  (∀ (i : Nat) (hi : i < ord.length), ∀ r, r ∈ rules →
    ∀ l, r.head = Head.lit l → l.fluent = ord[i] →
    ∀ f, f ∈ r.body.fluents → f ∈ ord.take i)

theorem evalAcyclicList_append (rules : CausalTheory) (Y : List Lit) (ret : List Fluent)
    (s v0 : Valuation) (xs ys : List Fluent) :
    evalAcyclicList rules Y ret s v0 (xs ++ ys) =
    match evalAcyclicList rules Y ret s v0 xs with
    | none => none
    | some v1 => evalAcyclicList rules Y ret s v1 ys := by
  induction xs generalizing v0 with
  | nil => rfl
  | cons hd tl ih =>
    show (match assignNextFluent rules Y ret s v0 hd with
          | none => none
          | some v1 => evalAcyclicList rules Y ret s v1 (tl ++ ys)) =
         (match (match assignNextFluent rules Y ret s v0 hd with
                 | none => none
                 | some v1 => evalAcyclicList rules Y ret s v1 tl) with
          | none => none
          | some v1 => evalAcyclicList rules Y ret s v1 ys)
    cases assignNextFluent rules Y ret s v0 hd with
    | none => rfl
    | some v1 => exact ih v1

theorem take_succ_eq_append {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length),
      xs.take (k + 1) = xs.take k ++ [xs[k]]
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | hd :: _, 0, _ => rfl
  | hd :: tl, k + 1, hk => by
    have hk' : k < tl.length := Nat.lt_of_succ_lt_succ hk
    show hd :: tl.take (k + 1) = (hd :: tl.take k) ++ [tl[k]'hk']
    rw [take_succ_eq_append tl k hk']
    rfl

theorem take_length_eq {α : Type} : ∀ (xs : List α), xs.take xs.length = xs
  | [] => rfl
  | hd :: tl => congrArg (List.cons hd) (take_length_eq tl)

private theorem headCauses_congr (rules : CausalTheory) (Y : List Lit) (f : Fluent)
    (u v : Valuation)
    (heq : ∀ r, r ∈ rules → ∀ b, r.head = Head.lit ⟨f, b⟩ → r.body.eval u = r.body.eval v) :
    headCauses rules Y u f = headCauses rules Y v f := by
  have hlit : ∀ b : Bool, reductHasLit rules u ⟨f, b⟩ = reductHasLit rules v ⟨f, b⟩ := by
    intro b
    cases hu : reductHasLit rules u ⟨f, b⟩ with
    | true =>
      match (reductHasLit_eq_true_iff rules u ⟨f, b⟩).mp hu with
      | ⟨r, hr, hh, hb⟩ =>
        have hbv : r.body.eval v = true := by rw [← heq r hr b hh]; exact hb
        exact ((reductHasLit_eq_true_iff rules v ⟨f, b⟩).mpr ⟨r, hr, hh, hbv⟩).symm
    | false =>
      have hfu := (reductHasLit_eq_false_iff rules u ⟨f, b⟩).mp hu
      have hfv : reductHasLit rules v ⟨f, b⟩ = false := by
        apply (reductHasLit_eq_false_iff rules v ⟨f, b⟩).mpr
        intro r hr hh
        rw [← heq r hr b hh]
        exact hfu r hr hh
      exact hfv.symm
  unfold headCauses
  rw [hlit true, hlit false]

private theorem reductHasLit_rules_or_init_iff (rules : CausalTheory) (Y : List Lit)
    (v : Valuation) (l : Lit) :
    (reductHasLit rules v l || Y.any (fun x => decide (x = l))) = true ↔
    ∃ r, r ∈ rules ++ initRules Y ∧ r.head = Head.lit l ∧ r.body.eval v = true := by
  constructor
  · intro h
    cases bool_or_cases h with
    | inl hr =>
      match (reductHasLit_eq_true_iff rules v l).mp hr with
      | ⟨r, hrm, hh, hb⟩ => exact ⟨r, (mem_append_iff _ _ r).mpr (Or.inl hrm), hh, hb⟩
    | inr hy =>
      match (any_eq_true_iff _ Y).mp hy with
      | ⟨x, hxY, hxl⟩ =>
        have hxeq : x = l := of_decide_eq_true hxl
        subst hxeq
        exact ⟨⟨Head.lit x, Formula.top⟩,
          (mem_append_iff _ _ _).mpr (Or.inr ((mem_map_iff _ Y _).mpr ⟨x, hxY, rfl⟩)), rfl, rfl⟩
  · intro ⟨r, hrm, hh, hb⟩
    cases (mem_append_iff rules (initRules Y) r).mp hrm with
    | inl hr =>
      have ht := (reductHasLit_eq_true_iff rules v l).mpr ⟨r, hr, hh, hb⟩
      rw [ht]; rfl
    | inr hy =>
      match (mem_map_iff _ Y r).mp hy with
      | ⟨x, hxY, hreq⟩ =>
        rw [← hreq] at hh
        have hxl : x = l := Head.lit.inj hh
        have ht : Y.any (fun z => decide (z = l)) = true :=
          (any_eq_true_iff _ Y).mpr ⟨x, hxY, decide_eq_true hxl⟩
        rw [ht]
        cases reductHasLit rules v l <;> rfl

/-- Core completeness theorem for Proposition 3: every causal explanation `s'` of the single-step
    theory forces `evalAcyclicStep = some vf` with `AgreeOn D'.sig.allFluents vf s'`. -/
theorem prop3_evalAcyclicStep_complete (R : RATSystem) (K : List ModId) (s : Valuation)
    (a : Action) (K' : List ModId) (Y : List Lit) (ord : List Fluent)
    (hOrd : IsAcyclicStepOrder (staticRules (activeDesc R K') ++
              dynamicRulesRAT (activeDesc R K) (activeDesc R K') s a)
              (activeDesc R K').sig.allFluents ord)
    (s' : Valuation)
    (hCE : IsCE (activeDesc R K').sig.allFluents (singleStepTheory R K s a K' Y) s') :
    ∃ vf, evalAcyclicStep R K s a K' Y ord = some vf ∧
      AgreeOn (activeDesc R K').sig.allFluents vf s' := by
  let D := activeDesc R K
  let D' := activeDesc R K'
  let rules := staticRules D' ++ dynamicRulesRAT D D' s a
  let ret := D.sig.basicFluents.filter (fun f => containsNat D'.sig.basicFluents f)
  have hStepMem : ∀ r, r ∈ rules ++ initRules Y → r ∈ singleStepTheory R K s a K' Y := by
    intro r hr
    unfold singleStepTheory
    cases (mem_append_iff rules (initRules Y) r).mp hr with
    | inl hr1 => exact (mem_append_iff _ _ r).mpr (Or.inl ((mem_append_iff _ _ r).mpr (Or.inl hr1)))
    | inr hr2 => exact (mem_append_iff _ _ r).mpr (Or.inr hr2)
  have hPrefix : ∀ (k : Nat), k ≤ ord.length →
      ∃ vk, evalAcyclicList rules Y ret s (fun _ => false) (ord.take k) = some vk ∧
        AgreeOn (ord.take k) vk s' := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => false, rfl, fun _ hx => by cases hx⟩
    | succ k ih =>
      intro hkle
      have hk : k < ord.length := Nat.lt_of_succ_le hkle
      have ⟨vk, hvkEq, hvkAg⟩ := ih (Nat.le_of_lt hk)
      rw [take_succ_eq_append ord k hk, evalAcyclicList_append, hvkEq]
      let fk := ord[k]
      have hfkAll : fk ∈ D'.sig.allFluents :=
        (hOrd.2.1 fk).mp ((mem_iff_exists_getElem ord fk).mpr ⟨k, hk, rfl⟩)
      have ⟨⟨rPos, hrPosMem, hrPosH, hrPosB⟩, hNoOpp⟩ := hCE.2 fk hfkAll
      have hCausesEq : headCauses rules Y vk fk = headCauses rules Y s' fk := by
        apply headCauses_congr rules Y fk vk s'
        intro r hr b hrb
        apply Formula.eval_congr_on_fluents
        intro g hg
        exact hvkAg g (hOrd.2.2.2 k hk r hr ⟨fk, b⟩ hrb rfl g hg)
      have hNotBoth : ∀ (hp hn : Bool), headCauses rules Y s' fk = (hp, hn) →
          hp = true → hn = true → False := by
        intro hp hn hc hpt hnt
        have hpEq : (reductHasLit rules s' ⟨fk, true⟩ || Y.any (fun l => decide (l = ⟨fk, true⟩))) = true := by
          unfold headCauses at hc
          exact Eq.trans (congrArg Prod.fst hc) hpt
        have hnEq : (reductHasLit rules s' ⟨fk, false⟩ || Y.any (fun l => decide (l = ⟨fk, false⟩))) = true := by
          unfold headCauses at hc
          exact Eq.trans (congrArg Prod.snd hc) hnt
        cases hsf : s' fk with
        | true =>
          match (reductHasLit_rules_or_init_iff rules Y s' ⟨fk, false⟩).mp hnEq with
          | ⟨r, hrm, hh, hb⟩ =>
            have hf := hNoOpp r (hStepMem r hrm) (by rw [hsf]; exact hh)
            rw [hf] at hb; exact Bool.noConfusion hb
        | false =>
          match (reductHasLit_rules_or_init_iff rules Y s' ⟨fk, true⟩).mp hpEq with
          | ⟨r, hrm, hh, hb⟩ =>
            have hf := hNoOpp r (hStepMem r hrm) (by rw [hsf]; exact hh)
            rw [hf] at hb; exact Bool.noConfusion hb
      have hStepVal : ∃ b : Bool, assignNextFluent rules Y ret s vk fk = some (setVal vk fk b) ∧ b = s' fk := by
        unfold assignNextFluent
        rw [hCausesEq]
        cases hc : headCauses rules Y s' fk with
        | mk hp hn =>
          cases hp with
          | true =>
            cases hn with
            | true => exact False.elim (hNotBoth true true hc rfl rfl)
            | false =>
              have hpEq : (reductHasLit rules s' ⟨fk, true⟩ || Y.any (fun l => decide (l = ⟨fk, true⟩))) = true :=
                congrArg Prod.fst hc
              have hsfTrue : s' fk = true := by
                cases hsf : s' fk with
                | true => rfl
                | false =>
                  match (reductHasLit_rules_or_init_iff rules Y s' ⟨fk, true⟩).mp hpEq with
                  | ⟨r, hrm, hh, hb⟩ =>
                    have hf := hNoOpp r (hStepMem r hrm) (by rw [hsf]; exact hh)
                    rw [hf] at hb; exact Bool.noConfusion hb
              exact ⟨true, rfl, hsfTrue.symm⟩
          | false =>
            cases hn with
            | true =>
              have hnEq : (reductHasLit rules s' ⟨fk, false⟩ || Y.any (fun l => decide (l = ⟨fk, false⟩))) = true :=
                congrArg Prod.snd hc
              have hsfFalse : s' fk = false := by
                cases hsf : s' fk with
                | false => rfl
                | true =>
                  match (reductHasLit_rules_or_init_iff rules Y s' ⟨fk, false⟩).mp hnEq with
                  | ⟨r, hrm, hh, hb⟩ =>
                    have hf := hNoOpp r (hStepMem r hrm) (by rw [hsf]; exact hh)
                    rw [hf] at hb; exact Bool.noConfusion hb
              exact ⟨false, rfl, hsfFalse.symm⟩
            | false =>
              have hNotRI : rPos ∉ rules ++ initRules Y := by
                intro hmem
                have htr := (reductHasLit_rules_or_init_iff rules Y s' ⟨fk, s' fk⟩).mpr
                  ⟨rPos, hmem, hrPosH, hrPosB⟩
                cases hsf : s' fk with
                | true =>
                  rw [hsf] at htr
                  have hf : (reductHasLit rules s' ⟨fk, true⟩ || Y.any (fun l => decide (l = ⟨fk, true⟩))) = false :=
                    congrArg Prod.fst hc
                  rw [hf] at htr; exact Bool.noConfusion htr
                | false =>
                  rw [hsf] at htr
                  have hf : (reductHasLit rules s' ⟨fk, false⟩ || Y.any (fun l => decide (l = ⟨fk, false⟩))) = false :=
                    congrArg Prod.snd hc
                  rw [hf] at htr; exact Bool.noConfusion htr
              have hIn : rPos ∈ inertiaRulesRAT D D' s := by
                unfold singleStepTheory at hrPosMem
                cases (mem_append_iff _ (initRules Y) rPos).mp hrPosMem with
                | inr hinit => exact False.elim (hNotRI ((mem_append_iff _ _ _).mpr (Or.inr hinit)))
                | inl h123 =>
                  cases (mem_append_iff rules (inertiaRulesRAT D D' s) rPos).mp h123 with
                  | inl hr1 => exact False.elim (hNotRI ((mem_append_iff _ _ _).mpr (Or.inl hr1)))
                  | inr hin => exact hin
              match (mem_map_iff _ ret rPos).mp hIn with
              | ⟨g, hgRet, hreq⟩ =>
                rw [← hreq] at hrPosH
                have hl := Head.lit.inj hrPosH
                have hgf : g = fk := congrArg Lit.fluent hl
                have hsfEq : s g = s' fk := congrArg Lit.pos hl
                rw [hgf] at hgRet hsfEq
                have hcont : containsNat ret fk = true := (containsNat_iff ret fk).mpr hgRet
                rw [hcont]
                exact ⟨s fk, rfl, hsfEq⟩
      match hStepVal with
      | ⟨b, hAssign, hbEq⟩ =>
        refine ⟨setVal vk fk b, ?_, ?_⟩
        · show (match assignNextFluent rules Y ret s vk fk with
                | none => none | some v1 => some v1) = some (setVal vk fk b)
          rw [hAssign]
        · intro x hx
          cases (mem_append_iff (ord.take k) [fk] x).mp hx with
          | inl hxt =>
            have hne : x ≠ fk := by
              intro hxf
              rw [hxf] at hxt
              exact not_mem_take_of_noDup hOrd.1 hk hxt
            rw [setVal_ne vk hne b]
            exact hvkAg x hxt
          | inr hxs =>
            have hxf : x = fk := by
              cases hxs with | head => rfl | tail _ hm => cases hm
            rw [hxf, setVal_self, hbEq]
  have ⟨vf, hvfEq, hvfAg⟩ := hPrefix ord.length (Nat.le_refl _)
  rw [take_length_eq] at hvfEq hvfAg
  have hvfAll : AgreeOn D'.sig.allFluents vf s' := fun f hf => hvfAg f ((hOrd.2.1 f).mpr hf)
  have hBotF : reductHasBot rules vf = false := by
    apply (reductHasBot_eq_false_iff rules vf).mpr
    intro r hr hh
    have hev : r.body.eval vf = r.body.eval s' :=
      Formula.eval_congr_on_fluents r.body vf s' (fun f hf => hvfAll f (hOrd.2.2.1 r hr f hf))
    rw [hev]
    exact hCE.1 r (hStepMem r ((mem_append_iff _ _ r).mpr (Or.inl hr))) hh
  refine ⟨vf, ?_, hvfAll⟩
  unfold evalAcyclicStep
  show (match evalAcyclicList rules Y ret s (fun _ => false) ord with
        | none => none | some v => if reductHasBot rules v then none else some v) = some vf
  rw [hvfEq]
  dsimp only
  rw [hBotF]
  rfl

/-- **T2 (Proposition 3):** Singleton combined initializer + acyclic fluent ordering yields
    at most one successor configuration (`|Succ_K(s, a)| <= 1`). -/
theorem prop3_acyclic_unique_successor (R : RATSystem) (K : List ModId) (s : Valuation)
    (a : Action) (Y : List Lit) (ord : List Fluent)
    (hInit : combinedInit R K (nextModules K a) s = [Y])
    (hOrd : IsAcyclicStepOrder (staticRules (activeDesc R (nextModules K a)) ++
              dynamicRulesRAT (activeDesc R K) (activeDesc R (nextModules K a)) s a)
              (activeDesc R (nextModules K a)).sig.allFluents ord) :
    UniqueSuccessorSpec (activeDesc R (nextModules K a)).sig.allFluents
      (fun s' => ratStep R ⟨K, s⟩ a ⟨nextModules K a, s'⟩) := by
  intro s1 s2 h1 h2
  have ⟨Y1, hY1mem, hCE1⟩ := h1.2.2.2.2
  have ⟨Y2, hY2mem, hCE2⟩ := h2.2.2.2.2
  rw [hInit] at hY1mem hY2mem
  have hY1 : Y1 = Y := by cases hY1mem with | head => rfl | tail _ hm => cases hm
  have hY2 : Y2 = Y := by cases hY2mem with | head => rfl | tail _ hm => cases hm
  subst Y1; subst Y2
  have ⟨vf1, hev1, hag1⟩ := prop3_evalAcyclicStep_complete R K s a (nextModules K a) Y ord hOrd s1 hCE1
  have ⟨vf2, hev2, hag2⟩ := prop3_evalAcyclicStep_complete R K s a (nextModules K a) Y ord hOrd s2 hCE2
  rw [hev1] at hev2
  have hveq : vf1 = vf2 := Option.some.inj hev2
  subst vf1
  exact agreeOn_trans (agreeOn_symm hag1) hag2

/-! ### T2 Sharpness Witness: Cyclic Static Dependency Admits 2 Distinct Closures -/

/-- Minimal cyclic static description: `g1 ⇐ g2`, `¬g1 ⇐ ¬g2`, `g2 ⇐ g1`, `¬g2 ⇐ ¬g1`. -/
def cyclicStaticDesc : ActionDesc :=
  { sig := { basicFluents := [], definedFluents := [0, 1], actions := [] }
    staticLaws :=
      [ ⟨Head.lit ⟨0, true⟩, Formula.atom 1⟩
      , ⟨Head.lit ⟨0, false⟩, Formula.neg (Formula.atom 1)⟩
      , ⟨Head.lit ⟨1, true⟩, Formula.atom 0⟩
      , ⟨Head.lit ⟨1, false⟩, Formula.neg (Formula.atom 0)⟩
      ]
    dynamicLaws := []
    nonExecLaws := [] }

/-- **T2 Sharpness Witness:** Dropping acyclicity allows two distinct causally explained
    completions (`(false, false)` and `(true, true)`) for the same empty basic assignment. -/
theorem t2_cyclic_static_two_closures_witness :
    inClosureDesc cyclicStaticDesc (fun _ => false) (fun _ => false) ∧
    inClosureDesc cyclicStaticDesc (fun _ => false) (fun _ => true) ∧
    ¬ AgreeOn cyclicStaticDesc.sig.allFluents (fun _ => false) (fun _ => true) := by
  refine ⟨⟨agreeOn_refl _ _, (isCE_iff_IsCE _ _ _).mp (by decide)⟩,
          ⟨(fun _ hx => by cases hx), (isCE_iff_IsCE _ _ _).mp (by decide)⟩, ?_⟩
  intro hag
  have h0 := hag 0 (List.Mem.head [1])
  exact Bool.noConfusion h0

end ActionCert.FixedAndUnique
