/-
  ActionCert.Semantics — RAT Action Descriptions, Theory Modules, Configurations & Transitions
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Formalizes Sections 2.4, 3.2-3.4, and 4.1-4.4 of Jianmin Ji (arXiv:2611.12300):
  - Action descriptions `D = <Σ, L^s, L^d, L^x>`, static closure `Cl_K(X)`, admissibility
  - RAT systems `<M, D_core, {Mod(M)}>` with pairwise compatibility & private-fluent disjointness
    certified via `ConstellationCore.PairwiseWitness`
  - Single-step causal theory `T_{K,s,a,K',Y}` (Eq. 8), `Enabled_K(s)`, `Next_K(a)`, `ratStep`
  - Multi-step execution `ratExec` and `ConstellationCore.Protocol.TransSys` reachability bridge
-/
import ActionCert.Syntax

namespace ActionCert.Semantics

open ConstellationCore
open ConstellationCore.CertComb
open ConstellationCore.Protocol
open ConstellationCore.PairwiseWitness
open ActionCert.Spec
open ActionCert.Syntax

/-- Ground RAT actions: ordinary domain action `ord`, module load `load`, module unload `unload`. -/
inductive Action where
  | ord (id : ActionId)
  | load (m : ModId)
  | unload (m : ModId)
  deriving Repr, DecidableEq, BEq

def Action.isReconf : Action → Bool
  | Action.ord _ => false
  | Action.load _ => true
  | Action.unload _ => true

/-- Static causal law `caused head if cond`. -/
structure StaticLaw where
  head : Head
  cond : Formula
  deriving Repr, DecidableEq, BEq

/-- Dynamic causal law `caused head if ifCond after act ∧ afterCond`. -/
structure DynamicLaw where
  head : Lit
  ifCond : Formula
  act : Action
  afterCond : Formula
  deriving Repr, DecidableEq, BEq

/-- Nonexecutability law `nonexecutable act if cond`. -/
structure NonExecLaw where
  act : Action
  cond : Formula
  deriving Repr, DecidableEq, BEq

/-- Action signature `Σ = <F^b, F^d, A>`. -/
structure Signature where
  basicFluents : List Fluent
  definedFluents : List Fluent
  actions : List Action
  deriving Repr, DecidableEq, BEq

def Signature.allFluents (sig : Signature) : List Fluent :=
  sig.basicFluents ++ sig.definedFluents

/-- Two signatures are compatible iff no basic fluent of one is a defined fluent of the other. -/
def Signature.compatible (s1 s2 : Signature) : Bool :=
  listsDisjoint s1.basicFluents s2.definedFluents &&
  listsDisjoint s2.basicFluents s1.definedFluents

/-- Ordinary action description `D = <Σ, L^s, L^d, L^x>`. -/
structure ActionDesc where
  sig : Signature
  staticLaws : List StaticLaw
  dynamicLaws : List DynamicLaw
  nonExecLaws : List NonExecLaw
  deriving Repr, DecidableEq, BEq

/-- RAT theory module `Mod(M) = <D_M, Init_M>` (Definition 1). -/
structure TheoryModule where
  id : ModId
  desc : ActionDesc
  initFn : Valuation → List (List Lit)

/-- Finite RAT system `R = <M, D_core, {Mod(M)}>` (Definition 2). -/
structure RATSystem where
  modules : List ModId
  core : ActionDesc
  modOf : ModId → TheoryModule

/-- RAT configuration `C = <K, s>` (Definition 3). -/
structure RATConfig where
  active : List ModId
  state : Valuation

/-! ### Action Containment & Signature Unions -/

def containsAct (xs : List Action) (a : Action) : Bool :=
  xs.any (fun y => decide (y = a))

theorem containsAct_iff (xs : List Action) (a : Action) :
    containsAct xs a = true ↔ a ∈ xs := by
  unfold containsAct
  constructor
  · intro h
    match (any_eq_true_iff (fun y => decide (y = a)) xs).mp h with
    | ⟨y, hy, heq⟩ =>
      have hya : y = a := of_decide_eq_true heq
      rw [← hya]
      exact hy
  · intro ha
    exact (any_eq_true_iff (fun y => decide (y = a)) xs).mpr ⟨a, ha, decide_eq_true rfl⟩

def unionSig (s1 s2 : Signature) : Signature :=
  { basicFluents := s1.basicFluents ++ s2.basicFluents
    definedFluents := s1.definedFluents ++ s2.definedFluents
    actions := s1.actions ++ s2.actions }

def unionDesc (d1 d2 : ActionDesc) : ActionDesc :=
  { sig := unionSig d1.sig d2.sig
    staticLaws := d1.staticLaws ++ d2.staticLaws
    dynamicLaws := d1.dynamicLaws ++ d2.dynamicLaws
    nonExecLaws := d1.nonExecLaws ++ d2.nonExecLaws }

/-- Active action description `D[K]` (Section 3.3). -/
def activeDesc (R : RATSystem) (K : List ModId) : ActionDesc :=
  K.foldl (fun acc m => unionDesc acc (R.modOf m).desc) R.core

/-- Private basic fluents `F^b_M = F^b(Σ_M) \ F^b(Σ_core)` (Section 3.2). -/
def privateBasic (R : RATSystem) (m : ModId) : List Fluent :=
  (R.modOf m).desc.sig.basicFluents.filter (fun f => !(containsNat R.core.sig.basicFluents f))

/-- Pairwise private basic-fluent disjointness across all distinct modules (`PairwiseWitness`). -/
def checkPrivateBasicPairwiseDisjoint (R : RATSystem) : Bool :=
  checkAllNatPairs (fun m1 m2 => listsDisjoint (privateBasic R m1) (privateBasic R m2)) R.modules

/-- Pairwise signature compatibility across core and all optional modules (`PairwiseWitness`). -/
def checkSignaturesCompatible (R : RATSystem) : Bool :=
  checkAll (fun m => Signature.compatible R.core.sig (R.modOf m).desc.sig) R.modules &&
  checkAllNatPairs (fun m1 m2 => Signature.compatible (R.modOf m1).desc.sig (R.modOf m2).desc.sig) R.modules

theorem checkPrivateBasicPairwiseDisjoint_sound (R : RATSystem)
    (h : checkPrivateBasicPairwiseDisjoint R = true) :
    PairwiseNonInterferenceSpec
      (fun m1 m2 => ∀ f, f ∈ privateBasic R m1 → f ∉ privateBasic R m2) R.modules := by
  intro i j hi hj hij
  have hp := checkAllNatPairs_sound
    (fun m1 m2 => listsDisjoint (privateBasic R m1) (privateBasic R m2)) R.modules h i j hi hj hij
  exact (listsDisjoint_iff _ _).mp hp

theorem checkSignaturesCompatible_sound (R : RATSystem)
    (h : checkSignaturesCompatible R = true) :
    (∀ m, m ∈ R.modules → Signature.compatible R.core.sig (R.modOf m).desc.sig = true) ∧
    PairwiseNonInterferenceSpec
      (fun m1 m2 => Signature.compatible (R.modOf m1).desc.sig (R.modOf m2).desc.sig = true) R.modules := by
  have hcore := checkAll_sound _ R.modules (bool_and_left h)
  have hpairs := checkAllNatPairs_sound _ R.modules (bool_and_right h)
  exact ⟨hcore, hpairs⟩

/-! ### `foldl` & Active Description Membership Characterization -/

theorem foldl_append {α β : Type} (f : β → α → β) (init : β) (xs ys : List α) :
    (xs ++ ys).foldl f init = ys.foldl f (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons hd tl ih => exact ih (f init hd)

theorem activeDesc_append_singleton (R : RATSystem) (K : List ModId) (m : ModId) :
    activeDesc R (K ++ [m]) = unionDesc (activeDesc R K) (R.modOf m).desc := by
  unfold activeDesc
  rw [foldl_append]
  rfl

private theorem activeDesc_basic_mem_aux (R : RATSystem) (K : List ModId) (acc : ActionDesc) (f : Fluent) :
    f ∈ (K.foldl (fun a m => unionDesc a (R.modOf m).desc) acc).sig.basicFluents ↔
    f ∈ acc.sig.basicFluents ∨ ∃ m, m ∈ K ∧ f ∈ (R.modOf m).desc.sig.basicFluents := by
  induction K generalizing acc with
  | nil =>
    exact ⟨Or.inl, fun h => match h with | Or.inl h1 => h1 | Or.inr ⟨_, hm, _⟩ => by cases hm⟩
  | cons hd tl ih =>
    show f ∈ (tl.foldl (fun a m => unionDesc a (R.modOf m).desc) (unionDesc acc (R.modOf hd).desc)).sig.basicFluents ↔ _
    rw [ih (unionDesc acc (R.modOf hd).desc)]
    show (f ∈ acc.sig.basicFluents ++ (R.modOf hd).desc.sig.basicFluents ∨ _) ↔ _
    rw [mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl ha => exact Or.inl ha
        | inr hh => exact Or.inr ⟨hd, List.Mem.head tl, hh⟩
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hmf⟩ => exact Or.inr ⟨m, List.Mem.tail hd hm, hmf⟩
    · intro h
      cases h with
      | inl ha => exact Or.inl (Or.inl ha)
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hmf⟩ =>
          cases hm with
          | head => exact Or.inl (Or.inr hmf)
          | tail _ htl => exact Or.inr ⟨m, htl, hmf⟩

theorem activeDesc_basic_mem (R : RATSystem) (K : List ModId) (f : Fluent) :
    f ∈ (activeDesc R K).sig.basicFluents ↔
    f ∈ R.core.sig.basicFluents ∨ ∃ m, m ∈ K ∧ f ∈ (R.modOf m).desc.sig.basicFluents :=
  activeDesc_basic_mem_aux R K R.core f

private theorem activeDesc_defined_mem_aux (R : RATSystem) (K : List ModId) (acc : ActionDesc) (f : Fluent) :
    f ∈ (K.foldl (fun a m => unionDesc a (R.modOf m).desc) acc).sig.definedFluents ↔
    f ∈ acc.sig.definedFluents ∨ ∃ m, m ∈ K ∧ f ∈ (R.modOf m).desc.sig.definedFluents := by
  induction K generalizing acc with
  | nil =>
    exact ⟨Or.inl, fun h => match h with | Or.inl h1 => h1 | Or.inr ⟨_, hm, _⟩ => by cases hm⟩
  | cons hd tl ih =>
    show f ∈ (tl.foldl (fun a m => unionDesc a (R.modOf m).desc) (unionDesc acc (R.modOf hd).desc)).sig.definedFluents ↔ _
    rw [ih (unionDesc acc (R.modOf hd).desc)]
    show (f ∈ acc.sig.definedFluents ++ (R.modOf hd).desc.sig.definedFluents ∨ _) ↔ _
    rw [mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl ha => exact Or.inl ha
        | inr hh => exact Or.inr ⟨hd, List.Mem.head tl, hh⟩
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hmf⟩ => exact Or.inr ⟨m, List.Mem.tail hd hm, hmf⟩
    · intro h
      cases h with
      | inl ha => exact Or.inl (Or.inl ha)
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hmf⟩ =>
          cases hm with
          | head => exact Or.inl (Or.inr hmf)
          | tail _ htl => exact Or.inr ⟨m, htl, hmf⟩

theorem activeDesc_defined_mem (R : RATSystem) (K : List ModId) (f : Fluent) :
    f ∈ (activeDesc R K).sig.definedFluents ↔
    f ∈ R.core.sig.definedFluents ∨ ∃ m, m ∈ K ∧ f ∈ (R.modOf m).desc.sig.definedFluents :=
  activeDesc_defined_mem_aux R K R.core f

private theorem activeDesc_actions_mem_aux (R : RATSystem) (K : List ModId) (acc : ActionDesc) (a : Action) :
    a ∈ (K.foldl (fun x m => unionDesc x (R.modOf m).desc) acc).sig.actions ↔
    a ∈ acc.sig.actions ∨ ∃ m, m ∈ K ∧ a ∈ (R.modOf m).desc.sig.actions := by
  induction K generalizing acc with
  | nil =>
    exact ⟨Or.inl, fun h => match h with | Or.inl h1 => h1 | Or.inr ⟨_, hm, _⟩ => by cases hm⟩
  | cons hd tl ih =>
    show a ∈ (tl.foldl (fun x m => unionDesc x (R.modOf m).desc) (unionDesc acc (R.modOf hd).desc)).sig.actions ↔ _
    rw [ih (unionDesc acc (R.modOf hd).desc)]
    show (a ∈ acc.sig.actions ++ (R.modOf hd).desc.sig.actions ∨ _) ↔ _
    rw [mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl ha => exact Or.inl ha
        | inr hh => exact Or.inr ⟨hd, List.Mem.head tl, hh⟩
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hma⟩ => exact Or.inr ⟨m, List.Mem.tail hd hm, hma⟩
    · intro h
      cases h with
      | inl ha => exact Or.inl (Or.inl ha)
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hma⟩ =>
          cases hm with
          | head => exact Or.inl (Or.inr hma)
          | tail _ htl => exact Or.inr ⟨m, htl, hma⟩

theorem activeDesc_actions_mem (R : RATSystem) (K : List ModId) (a : Action) :
    a ∈ (activeDesc R K).sig.actions ↔
    a ∈ R.core.sig.actions ∨ ∃ m, m ∈ K ∧ a ∈ (R.modOf m).desc.sig.actions :=
  activeDesc_actions_mem_aux R K R.core a

private theorem activeDesc_static_mem_aux (R : RATSystem) (K : List ModId) (acc : ActionDesc) (r : StaticLaw) :
    r ∈ (K.foldl (fun x m => unionDesc x (R.modOf m).desc) acc).staticLaws ↔
    r ∈ acc.staticLaws ∨ ∃ m, m ∈ K ∧ r ∈ (R.modOf m).desc.staticLaws := by
  induction K generalizing acc with
  | nil =>
    exact ⟨Or.inl, fun h => match h with | Or.inl h1 => h1 | Or.inr ⟨_, hm, _⟩ => by cases hm⟩
  | cons hd tl ih =>
    show r ∈ (tl.foldl (fun x m => unionDesc x (R.modOf m).desc) (unionDesc acc (R.modOf hd).desc)).staticLaws ↔ _
    rw [ih (unionDesc acc (R.modOf hd).desc)]
    show (r ∈ acc.staticLaws ++ (R.modOf hd).desc.staticLaws ∨ _) ↔ _
    rw [mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl ha => exact Or.inl ha
        | inr hh => exact Or.inr ⟨hd, List.Mem.head tl, hh⟩
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hmr⟩ => exact Or.inr ⟨m, List.Mem.tail hd hm, hmr⟩
    · intro h
      cases h with
      | inl ha => exact Or.inl (Or.inl ha)
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hmr⟩ =>
          cases hm with
          | head => exact Or.inl (Or.inr hmr)
          | tail _ htl => exact Or.inr ⟨m, htl, hmr⟩

theorem activeDesc_static_mem (R : RATSystem) (K : List ModId) (r : StaticLaw) :
    r ∈ (activeDesc R K).staticLaws ↔
    r ∈ R.core.staticLaws ∨ ∃ m, m ∈ K ∧ r ∈ (R.modOf m).desc.staticLaws :=
  activeDesc_static_mem_aux R K R.core r

private theorem activeDesc_dynamic_mem_aux (R : RATSystem) (K : List ModId) (acc : ActionDesc) (r : DynamicLaw) :
    r ∈ (K.foldl (fun x m => unionDesc x (R.modOf m).desc) acc).dynamicLaws ↔
    r ∈ acc.dynamicLaws ∨ ∃ m, m ∈ K ∧ r ∈ (R.modOf m).desc.dynamicLaws := by
  induction K generalizing acc with
  | nil =>
    exact ⟨Or.inl, fun h => match h with | Or.inl h1 => h1 | Or.inr ⟨_, hm, _⟩ => by cases hm⟩
  | cons hd tl ih =>
    show r ∈ (tl.foldl (fun x m => unionDesc x (R.modOf m).desc) (unionDesc acc (R.modOf hd).desc)).dynamicLaws ↔ _
    rw [ih (unionDesc acc (R.modOf hd).desc)]
    show (r ∈ acc.dynamicLaws ++ (R.modOf hd).desc.dynamicLaws ∨ _) ↔ _
    rw [mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl ha => exact Or.inl ha
        | inr hh => exact Or.inr ⟨hd, List.Mem.head tl, hh⟩
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hmr⟩ => exact Or.inr ⟨m, List.Mem.tail hd hm, hmr⟩
    · intro h
      cases h with
      | inl ha => exact Or.inl (Or.inl ha)
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hmr⟩ =>
          cases hm with
          | head => exact Or.inl (Or.inr hmr)
          | tail _ htl => exact Or.inr ⟨m, htl, hmr⟩

theorem activeDesc_dynamic_mem (R : RATSystem) (K : List ModId) (r : DynamicLaw) :
    r ∈ (activeDesc R K).dynamicLaws ↔
    r ∈ R.core.dynamicLaws ∨ ∃ m, m ∈ K ∧ r ∈ (R.modOf m).desc.dynamicLaws :=
  activeDesc_dynamic_mem_aux R K R.core r

private theorem activeDesc_nonExec_mem_aux (R : RATSystem) (K : List ModId) (acc : ActionDesc) (r : NonExecLaw) :
    r ∈ (K.foldl (fun x m => unionDesc x (R.modOf m).desc) acc).nonExecLaws ↔
    r ∈ acc.nonExecLaws ∨ ∃ m, m ∈ K ∧ r ∈ (R.modOf m).desc.nonExecLaws := by
  induction K generalizing acc with
  | nil =>
    exact ⟨Or.inl, fun h => match h with | Or.inl h1 => h1 | Or.inr ⟨_, hm, _⟩ => by cases hm⟩
  | cons hd tl ih =>
    show r ∈ (tl.foldl (fun x m => unionDesc x (R.modOf m).desc) (unionDesc acc (R.modOf hd).desc)).nonExecLaws ↔ _
    rw [ih (unionDesc acc (R.modOf hd).desc)]
    show (r ∈ acc.nonExecLaws ++ (R.modOf hd).desc.nonExecLaws ∨ _) ↔ _
    rw [mem_append_iff]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl ha => exact Or.inl ha
        | inr hh => exact Or.inr ⟨hd, List.Mem.head tl, hh⟩
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hmr⟩ => exact Or.inr ⟨m, List.Mem.tail hd hm, hmr⟩
    · intro h
      cases h with
      | inl ha => exact Or.inl (Or.inl ha)
      | inr h2 =>
        match h2 with
        | ⟨m, hm, hmr⟩ =>
          cases hm with
          | head => exact Or.inl (Or.inr hmr)
          | tail _ htl => exact Or.inr ⟨m, htl, hmr⟩

theorem activeDesc_nonExec_mem (R : RATSystem) (K : List ModId) (r : NonExecLaw) :
    r ∈ (activeDesc R K).nonExecLaws ↔
    r ∈ R.core.nonExecLaws ∨ ∃ m, m ∈ K ∧ r ∈ (R.modOf m).desc.nonExecLaws :=
  activeDesc_nonExec_mem_aux R K R.core r

/-! ### Ordinary Causal Action Description Semantics (Section 2.4) -/

def isBlockedDesc (D : ActionDesc) (a : Action) (s : Valuation) : Bool :=
  D.nonExecLaws.any (fun r => decide (r.act = a) && r.cond.eval s)

def isEnabledDesc (D : ActionDesc) (a : Action) (s : Valuation) : Bool :=
  containsAct D.sig.actions a && !(isBlockedDesc D a s)

def basicFactRules (bs : List Fluent) (X : Valuation) : CausalTheory :=
  bs.map (fun f => ⟨Head.lit ⟨f, X f⟩, Formula.top⟩)

def staticRules (D : ActionDesc) : CausalTheory :=
  D.staticLaws.map (fun r => ⟨r.head, r.cond⟩)

/-- State theory `CT_D(X)` (Equation 1 & Equation 4). -/
def stateTheoryDesc (D : ActionDesc) (X : Valuation) : CausalTheory :=
  basicFactRules D.sig.basicFluents X ++ staticRules D

/-- Causal static closure `s ∈ Cl_D(X)` (Equation 5). -/
def inClosureDesc (D : ActionDesc) (X s : Valuation) : Prop :=
  AgreeOn D.sig.basicFluents X s ∧ IsCE D.sig.allFluents (stateTheoryDesc D X) s

/-- Executable static admissibility check `s ∈ Cl_D(Base_D(s))`. -/
def isAdmissibleDescBool (D : ActionDesc) (s : Valuation) : Bool :=
  isCE D.sig.allFluents (stateTheoryDesc D s) s

/-- Declarative static admissibility `s ∈ Cl_D(Base_D(s))`. -/
def isAdmissibleDesc (D : ActionDesc) (s : Valuation) : Prop :=
  inClosureDesc D s s

theorem isAdmissibleDescBool_iff (D : ActionDesc) (s : Valuation) :
    isAdmissibleDescBool D s = true ↔ isAdmissibleDesc D s := by
  unfold isAdmissibleDescBool isAdmissibleDesc inClosureDesc
  rw [isCE_iff_IsCE]
  exact ⟨fun h => ⟨agreeOn_refl _ _, h⟩, fun h => h.2⟩

/-- Ordinary dynamic rules for action `a` from state `s`. -/
def ordDynamicRules (D : ActionDesc) (s : Valuation) (a : Action) : CausalTheory :=
  (D.dynamicLaws.filter (fun r => decide (r.act = a) && r.afterCond.eval s)).map
    (fun r => ⟨Head.lit r.head, r.ifCond⟩)

/-- Ordinary inertia rules `{ℓ ⇐ ℓ | ℓ ∈ Base_D(s)}`. -/
def ordInertiaRules (D : ActionDesc) (s : Valuation) : CausalTheory :=
  D.sig.basicFluents.map (fun f => ⟨Head.lit ⟨f, s f⟩, Formula.ofLit ⟨f, s f⟩⟩)

/-- Ordinary single-step causal theory `T_{D,s,a}` (Equation 2). -/
def ordStepTheory (D : ActionDesc) (s : Valuation) (a : Action) : CausalTheory :=
  staticRules D ++ ordDynamicRules D s a ++ ordInertiaRules D s

/-- Ordinary transition relation `s →_D^a s'` (Equation 3). -/
def ordTransition (D : ActionDesc) (s : Valuation) (a : Action) (s' : Valuation) : Prop :=
  isAdmissibleDesc D s ∧
  isAdmissibleDesc D s' ∧
  isEnabledDesc D a s = true ∧
  IsCE D.sig.allFluents (ordStepTheory D s a) s'

/-- Multi-step ordinary execution over a finite action sequence. -/
inductive ordExec (D : ActionDesc) : Valuation → List Action → Valuation → Prop where
  | nil {s : Valuation} : isAdmissibleDesc D s → ordExec D s [] s
  | cons {s1 s2 s3 : Valuation} {a : Action} {α : List Action} :
      ordTransition D s1 a s2 → ordExec D s2 α s3 → ordExec D s1 (a :: α) s3

/-! ### RAT Transition Semantics (Sections 4.2-4.4) -/

/-- Module-status-aware executability `a ∈ Enabled_K(s)` (Equation 6). -/
def isEnabledRAT (R : RATSystem) (K : List ModId) (a : Action) (s : Valuation) : Bool :=
  isEnabledDesc (activeDesc R K) a s &&
  match a with
  | Action.ord _ => true
  | Action.load m => !(containsNat K m)
  | Action.unload m => containsNat K m

/-- Next active module set `Next_K(a)` (Equation 7). -/
def nextModules (K : List ModId) : Action → List ModId
  | Action.ord _ => K
  | Action.load m => if containsNat K m then K else K ++ [m]
  | Action.unload m => K.filter (fun x => !(decide (x = m)))

/-- Newly activated modules `K' \ K`. -/
def newModules (K K' : List ModId) : List ModId :=
  K'.filter (fun m => !(containsNat K m))

def cartAppend : List (List Lit) → List (List Lit) → List (List Lit)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => x ++ y) ++ cartAppend xs ys

/-- Combined initializer `Init_{K -> K'}(s)` (Section 4.3). -/
def combinedInit (R : RATSystem) (K K' : List ModId) (s : Valuation) : List (List Lit) :=
  (newModules K K').foldl (fun acc m => cartAppend acc ((R.modOf m).initFn s)) [[]]

/-- Target applicability of a dynamic law after action (Section 4.3, unsimplified `Fl(ψ)`). -/
def targetApplicable (D' : ActionDesc) (law : DynamicLaw) : Bool :=
  containsNat D'.sig.basicFluents law.head.fluent &&
  listSubset law.ifCond.fluents D'.sig.allFluents

/-- Selected target-applicable dynamic rules `Dynamic(K, s, a, K')` (Section 4.3). -/
def dynamicRulesRAT (D D' : ActionDesc) (s : Valuation) (a : Action) : CausalTheory :=
  (D.dynamicLaws.filter (fun r => decide (r.act = a) && r.afterCond.eval s && targetApplicable D' r)).map
    (fun r => ⟨Head.lit r.head, r.ifCond⟩)

/-- Retained basic-fluent inertia rules `{ℓ ⇐ ℓ | ℓ ∈ s ∩ Lit(F^b[K] ∩ F^b[K'])}`. -/
def inertiaRulesRAT (D D' : ActionDesc) (s : Valuation) : CausalTheory :=
  (D.sig.basicFluents.filter (fun f => containsNat D'.sig.basicFluents f)).map
    (fun f => ⟨Head.lit ⟨f, s f⟩, Formula.ofLit ⟨f, s f⟩⟩)

/-- Initialization fact rules `{ℓ ⇐ ⊤ | ℓ ∈ Y}`. -/
def initRules (Y : List Lit) : CausalTheory :=
  Y.map (fun l => ⟨Head.lit l, Formula.top⟩)

/-- RAT single-step causal theory `T_{K,s,a,K',Y}` (Equation 8). -/
def singleStepTheory (R : RATSystem) (K : List ModId) (s : Valuation)
    (a : Action) (K' : List ModId) (Y : List Lit) : CausalTheory :=
  let D := activeDesc R K
  let D' := activeDesc R K'
  staticRules D' ++ dynamicRulesRAT D D' s a ++ inertiaRulesRAT D D' s ++ initRules Y

/-- RAT configuration admissibility `<K, s>` admissible under `D[K]`. -/
def ratAdmissible (R : RATSystem) (c : RATConfig) : Prop :=
  isAdmissibleDesc (activeDesc R c.active) c.state

/-- Executable RAT single-step transition checker (for a given candidate `c'` and init `Y`). -/
def checkRatStepWithInit (R : RATSystem) (c : RATConfig) (a : Action) (c' : RATConfig)
    (Y : List Lit) : Bool :=
  isAdmissibleDescBool (activeDesc R c.active) c.state &&
  isAdmissibleDescBool (activeDesc R c'.active) c'.state &&
  isEnabledRAT R c.active a c.state &&
  decide (c'.active = nextModules c.active a) &&
  isCE (activeDesc R c'.active).sig.allFluents (singleStepTheory R c.active c.state a c'.active Y) c'.state

/-- RAT transition relation `<K, s> →_RAT^a <K', s'>` (Definition 4). -/
def ratStep (R : RATSystem) (c : RATConfig) (a : Action) (c' : RATConfig) : Prop :=
  ratAdmissible R c ∧
  ratAdmissible R c' ∧
  isEnabledRAT R c.active a c.state = true ∧
  c'.active = nextModules c.active a ∧
  ∃ Y, Y ∈ combinedInit R c.active c'.active c.state ∧
    IsCE (activeDesc R c'.active).sig.allFluents
      (singleStepTheory R c.active c.state a c'.active Y) c'.state

/-- Multi-step RAT execution `<K0, s0> →_RAT^α <Kh, sh>` (Section 4.4). -/
inductive ratExec (R : RATSystem) : RATConfig → List Action → RATConfig → Prop where
  | nil {c : RATConfig} : ratAdmissible R c → ratExec R c [] c
  | cons {c1 c2 c3 : RATConfig} {a : Action} {α : List Action} :
      ratStep R c1 a c2 → ratExec R c2 α c3 → ratExec R c1 (a :: α) c3

/-! ### Well-Formedness & Auto-Admissibility Lemma (Section 4.4) -/

/-- Well-formedness of an action description: disjoint basic/defined fluents & declared symbols. -/
def WellFormedDesc (D : ActionDesc) : Prop :=
  (∀ f, f ∈ D.sig.basicFluents → f ∉ D.sig.definedFluents) ∧
  (∀ r, r ∈ D.staticLaws →
    (∀ l, r.head = Head.lit l → l.fluent ∈ D.sig.allFluents) ∧
    (∀ f, f ∈ r.cond.fluents → f ∈ D.sig.allFluents)) ∧
  (∀ r, r ∈ D.dynamicLaws →
    r.head.fluent ∈ D.sig.basicFluents ∧
    r.act ∈ D.sig.actions ∧
    (∀ f, f ∈ r.ifCond.fluents → f ∈ D.sig.allFluents) ∧
    (∀ f, f ∈ r.afterCond.fluents → f ∈ D.sig.allFluents)) ∧
  (∀ r, r ∈ D.nonExecLaws →
    r.act ∈ D.sig.actions ∧
    (∀ f, f ∈ r.cond.fluents → f ∈ D.sig.allFluents))

/-- Executable checker for `WellFormedDesc` using `ConstellationCore.CertComb.checkAll`. -/
def checkWellFormedDesc (D : ActionDesc) : Bool :=
  listsDisjoint D.sig.basicFluents D.sig.definedFluents &&
  checkAll (fun r =>
    (match r.head with | Head.bot => true | Head.lit l => containsNat D.sig.allFluents l.fluent) &&
    listSubset r.cond.fluents D.sig.allFluents) D.staticLaws &&
  checkAll (fun r =>
    containsNat D.sig.basicFluents r.head.fluent &&
    containsAct D.sig.actions r.act &&
    listSubset r.ifCond.fluents D.sig.allFluents &&
    listSubset r.afterCond.fluents D.sig.allFluents) D.dynamicLaws &&
  checkAll (fun r =>
    containsAct D.sig.actions r.act &&
    listSubset r.cond.fluents D.sig.allFluents) D.nonExecLaws

theorem checkWellFormedDesc_sound (D : ActionDesc) (h : checkWellFormedDesc D = true) :
    WellFormedDesc D := by
  unfold checkWellFormedDesc at h
  have h123 := bool_and_left h
  have h4 := bool_and_right h
  have h12 := bool_and_left h123
  have h3 := bool_and_right h123
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  refine ⟨(listsDisjoint_iff _ _).mp h1, ?_, ?_, ?_⟩
  · intro r hr
    have hrc := checkAll_sound _ D.staticLaws h2 r hr
    have hh := bool_and_left hrc
    have hb := bool_and_right hrc
    refine ⟨?_, (listSubset_iff _ _).mp hb⟩
    intro l hl
    rw [hl] at hh
    exact (containsNat_iff _ _).mp hh
  · intro r hr
    have hrc := checkAll_sound _ D.dynamicLaws h3 r hr
    have h123d := bool_and_left hrc
    have h4d := bool_and_right hrc
    have h12d := bool_and_left h123d
    have h3d := bool_and_right h123d
    have h1d := bool_and_left h12d
    have h2d := bool_and_right h12d
    exact ⟨(containsNat_iff _ _).mp h1d, (containsAct_iff _ _).mp h2d,
           (listSubset_iff _ _).mp h3d, (listSubset_iff _ _).mp h4d⟩
  · intro r hr
    have hrc := checkAll_sound _ D.nonExecLaws h4 r hr
    exact ⟨(containsAct_iff _ _).mp (bool_and_left hrc),
           (listSubset_iff _ _).mp (bool_and_right hrc)⟩

/-- Helper: every literal in `Y` targets a basic fluent of `D'`. -/
def InitInBasic (D' : ActionDesc) (Y : List Lit) : Prop :=
  ∀ l, l ∈ Y → l.fluent ∈ D'.sig.basicFluents

/-- Section 4.4 Auto-Admissibility: any causal explanation of `T_{K,s,a,K',Y}` is automatically
    causally admissible under `D[K']` (provided basic & defined fluents are disjoint and `Y`
    only assigns basic fluents of `D[K']`). -/
theorem admissible_of_singleStep_IsCE (R : RATSystem) (K K' : List ModId) (s s' : Valuation)
    (a : Action) (Y : List Lit)
    (hdisj : ∀ f, f ∈ (activeDesc R K').sig.basicFluents → f ∉ (activeDesc R K').sig.definedFluents)
    (hY : InitInBasic (activeDesc R K') Y)
    (hce : IsCE (activeDesc R K').sig.allFluents (singleStepTheory R K s a K' Y) s') :
    isAdmissibleDesc (activeDesc R K') s' := by
  let D := activeDesc R K
  let D' := activeDesc R K'
  have ⟨hbot, hat⟩ := hce
  refine ⟨agreeOn_refl _ _, ?_, ?_⟩
  · intro r hr hh
    cases (mem_append_iff (basicFactRules D'.sig.basicFluents s') (staticRules D') r).mp hr with
    | inl hbf =>
      match (mem_map_iff _ _ r).mp hbf with
      | ⟨f, _, hreq⟩ => rw [← hreq] at hh; exact Head.noConfusion hh
    | inr hst =>
      have hmem : r ∈ singleStepTheory R K s a K' Y := by
        unfold singleStepTheory
        exact (mem_append_iff _ _ r).mpr (Or.inl ((mem_append_iff _ _ r).mpr
          (Or.inl ((mem_append_iff _ _ r).mpr (Or.inl hst)))))
      exact hbot r hmem hh
  · intro f hf
    have ⟨⟨r, hr, hh, hb⟩, hno⟩ := hat f hf
    cases (mem_append_iff D'.sig.basicFluents D'.sig.definedFluents f).mp hf with
    | inl hfb =>
      refine ⟨⟨⟨Head.lit ⟨f, s' f⟩, Formula.top⟩, ?_, rfl, rfl⟩, ?_⟩
      · exact (mem_append_iff _ _ _).mpr (Or.inl ((mem_map_iff _ _ _).mpr ⟨f, hfb, rfl⟩))
      · intro r' hr' hh'
        cases (mem_append_iff (basicFactRules D'.sig.basicFluents s') (staticRules D') r').mp hr' with
        | inl hbf =>
          match (mem_map_iff _ _ r').mp hbf with
          | ⟨g, _, hreq⟩ =>
            rw [← hreq] at hh'
            have hl := Head.lit.inj hh'
            have hgf : g = f := congrArg Lit.fluent hl
            have hpos : s' g = !(s' f) := congrArg Lit.pos hl
            rw [hgf] at hpos
            cases hsf : s' f with
            | true => rw [hsf] at hpos; exact Bool.noConfusion hpos
            | false => rw [hsf] at hpos; exact Bool.noConfusion hpos
        | inr hst =>
          have hmem : r' ∈ singleStepTheory R K s a K' Y := by
            unfold singleStepTheory
            exact (mem_append_iff _ _ r').mpr (Or.inl ((mem_append_iff _ _ r').mpr
              (Or.inl ((mem_append_iff _ _ r').mpr (Or.inl hst)))))
          exact hno r' hmem hh'
    | inr hfd =>
      have hnotb : f ∉ D'.sig.basicFluents := fun hfb => hdisj f hfb hfd
      have hr_static : r ∈ staticRules D' := by
        unfold singleStepTheory at hr
        cases (mem_append_iff _ (initRules Y) r).mp hr with
        | inr hinit =>
          match (mem_map_iff _ Y r).mp hinit with
          | ⟨l, hlY, hreq⟩ =>
            rw [← hreq] at hh
            have hlf : l.fluent = f := congrArg Lit.fluent (Head.lit.inj hh)
            exact False.elim (hnotb (hlf ▸ hY l hlY))
        | inl h123 =>
          cases (mem_append_iff _ (inertiaRulesRAT D D' s) r).mp h123 with
          | inr hin =>
            match (mem_map_iff _ _ r).mp hin with
            | ⟨g, hg, hreq⟩ =>
              rw [← hreq] at hh
              have hgf : g = f := congrArg Lit.fluent (Head.lit.inj hh)
              have hgb := (containsNat_iff D'.sig.basicFluents g).mp ((mem_filter_iff _ _ g).mp hg).2
              exact False.elim (hnotb (hgf ▸ hgb))
          | inl h12 =>
            cases (mem_append_iff (staticRules D') (dynamicRulesRAT D D' s a) r).mp h12 with
            | inl hst => exact hst
            | inr hdyn =>
              match (mem_map_iff _ _ r).mp hdyn with
              | ⟨law, hlaw, hreq⟩ =>
                rw [← hreq] at hh
                have hlf : law.head.fluent = f := congrArg Lit.fluent (Head.lit.inj hh)
                have hta := bool_and_right ((mem_filter_iff _ _ law).mp hlaw).2
                have hlb := (containsNat_iff D'.sig.basicFluents law.head.fluent).mp (bool_and_left hta)
                exact False.elim (hnotb (hlf ▸ hlb))
      refine ⟨⟨r, (mem_append_iff _ _ r).mpr (Or.inr hr_static), hh, hb⟩, ?_⟩
      intro r' hr' hh'
      cases (mem_append_iff (basicFactRules D'.sig.basicFluents s') (staticRules D') r').mp hr' with
      | inl hbf =>
        match (mem_map_iff _ _ r').mp hbf with
        | ⟨g, hgb, hreq⟩ =>
          rw [← hreq] at hh'
          have hgf : g = f := congrArg Lit.fluent (Head.lit.inj hh')
          exact False.elim (hnotb (hgf ▸ hgb))
      | inr hst =>
        have hmem : r' ∈ singleStepTheory R K s a K' Y := by
          unfold singleStepTheory
          exact (mem_append_iff _ _ r').mpr (Or.inl ((mem_append_iff _ _ r').mpr
            (Or.inl ((mem_append_iff _ _ r').mpr (Or.inl hst)))))
        exact hno r' hmem hh'

/-! ### `ConstellationCore.Protocol` Transition-System & Epoch Monotonicity Bridge -/

/-- Lift a RAT system into a `ConstellationCore.Protocol.TransSys RATConfig`. -/
def ratTransSys (R : RATSystem) (initP : RATConfig → Prop) : TransSys RATConfig :=
  { init := initP
    step := fun c c' => ∃ a, ratStep R c a c' }

/-- Lift a load-only (no-unload) RAT subsystem into `TransSys RATConfig`. -/
def ratNoUnloadTransSys (R : RATSystem) (initP : RATConfig → Prop) : TransSys RATConfig :=
  { init := initP
    step := fun c c' => ∃ a, (match a with | Action.ord _ => True | Action.load _ => True | Action.unload _ => False) ∧ ratStep R c a c' }

theorem rat_inv_holds_all_reachable (R : RATSystem) (initP Inv : RATConfig → Prop)
    (hInit : ∀ c, initP c → Inv c)
    (hStep : ∀ c c' a, Inv c → ratStep R c a c' → Inv c') :
    ReachableInvariantSpec (ratTransSys R initP) Inv := by
  apply inv_holds_all_reachable (ratTransSys R initP) Inv
  exact ⟨hInit, fun c c' hInv ⟨a, hst⟩ => hStep c c' a hInv hst⟩

theorem rat_admissible_all_reachable (R : RATSystem) (initP : RATConfig → Prop)
    (hInit : ∀ c, initP c → ratAdmissible R c) :
    ReachableInvariantSpec (ratTransSys R initP) (ratAdmissible R) :=
  rat_inv_holds_all_reachable R initP (ratAdmissible R) hInit (fun _ _ _ _ hst => hst.2.1)

theorem rat_no_unload_active_count_mono (R : RATSystem) (initP : RATConfig → Prop) :
    EpochMono (ratNoUnloadTransSys R initP) (fun c => c.active.length) := by
  intro c c' ⟨a, hnu, hst⟩
  have hact := hst.2.2.2.1
  show c.active.length ≤ c'.active.length
  rw [hact]
  cases a with
  | ord _ => exact Nat.le_refl _
  | unload _ => exact False.elim hnu
  | load m =>
    show c.active.length ≤ (if containsNat c.active m then c.active else c.active ++ [m]).length
    cases containsNat c.active m with
    | true => exact Nat.le_refl _
    | false =>
      show c.active.length ≤ (c.active ++ [m]).length
      rw [List.length_append]
      exact Nat.le_add_right c.active.length 1

theorem rat_no_unload_no_module_count_rollback (R : RATSystem) (initP : RATConfig → Prop)
    {c0 c : RATConfig} (hr : ReachableFrom (ratNoUnloadTransSys R initP) c0 c) :
    c0.active.length ≤ c.active.length :=
  epoch_mono_reachable (ratNoUnloadTransSys R initP) (fun x => x.active.length)
    (rat_no_unload_active_count_mono R initP) hr

/-! ### Active-Set Permutation Invariance (`SameElems K1 K2`) -/

theorem activeDesc_sameElems (R : RATSystem) {K1 K2 : List ModId} (hK : SameElems K1 K2) :
    SameElems (activeDesc R K1).sig.basicFluents (activeDesc R K2).sig.basicFluents ∧
    SameElems (activeDesc R K1).sig.definedFluents (activeDesc R K2).sig.definedFluents ∧
    SameElems (activeDesc R K1).sig.allFluents (activeDesc R K2).sig.allFluents ∧
    SameElems (activeDesc R K1).sig.actions (activeDesc R K2).sig.actions ∧
    SameElems (activeDesc R K1).staticLaws (activeDesc R K2).staticLaws ∧
    SameElems (activeDesc R K1).dynamicLaws (activeDesc R K2).dynamicLaws ∧
    SameElems (activeDesc R K1).nonExecLaws (activeDesc R K2).nonExecLaws := by
  have hb : SameElems (activeDesc R K1).sig.basicFluents (activeDesc R K2).sig.basicFluents := by
    intro f
    rw [activeDesc_basic_mem, activeDesc_basic_mem]
    constructor
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, hf⟩ => exact Or.inr ⟨m, (hK m).mp hm, hf⟩
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, hf⟩ => exact Or.inr ⟨m, (hK m).mpr hm, hf⟩
  have hd : SameElems (activeDesc R K1).sig.definedFluents (activeDesc R K2).sig.definedFluents := by
    intro f
    rw [activeDesc_defined_mem, activeDesc_defined_mem]
    constructor
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, hf⟩ => exact Or.inr ⟨m, (hK m).mp hm, hf⟩
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, hf⟩ => exact Or.inr ⟨m, (hK m).mpr hm, hf⟩
  have hall : SameElems (activeDesc R K1).sig.allFluents (activeDesc R K2).sig.allFluents := by
    intro f
    unfold Signature.allFluents
    rw [mem_append_iff, mem_append_iff, hb f, hd f]
  have ha : SameElems (activeDesc R K1).sig.actions (activeDesc R K2).sig.actions := by
    intro a
    rw [activeDesc_actions_mem, activeDesc_actions_mem]
    constructor
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, ha'⟩ => exact Or.inr ⟨m, (hK m).mp hm, ha'⟩
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, ha'⟩ => exact Or.inr ⟨m, (hK m).mpr hm, ha'⟩
  have hst : SameElems (activeDesc R K1).staticLaws (activeDesc R K2).staticLaws := by
    intro r
    rw [activeDesc_static_mem, activeDesc_static_mem]
    constructor
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, hr⟩ => exact Or.inr ⟨m, (hK m).mp hm, hr⟩
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, hr⟩ => exact Or.inr ⟨m, (hK m).mpr hm, hr⟩
  have hdy : SameElems (activeDesc R K1).dynamicLaws (activeDesc R K2).dynamicLaws := by
    intro r
    rw [activeDesc_dynamic_mem, activeDesc_dynamic_mem]
    constructor
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, hr⟩ => exact Or.inr ⟨m, (hK m).mp hm, hr⟩
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, hr⟩ => exact Or.inr ⟨m, (hK m).mpr hm, hr⟩
  have hnx : SameElems (activeDesc R K1).nonExecLaws (activeDesc R K2).nonExecLaws := by
    intro r
    rw [activeDesc_nonExec_mem, activeDesc_nonExec_mem]
    constructor
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, hr⟩ => exact Or.inr ⟨m, (hK m).mp hm, hr⟩
    · intro h; cases h with | inl hc => exact Or.inl hc | inr h2 => match h2 with | ⟨m, hm, hr⟩ => exact Or.inr ⟨m, (hK m).mpr hm, hr⟩
  exact ⟨hb, hd, hall, ha, hst, hdy, hnx⟩

end ActionCert.Semantics
