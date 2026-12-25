/-
  ActionCert.Syntax — Finite Ground Propositional Syntax & Literal-Headed Causal Theories
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Formalizes Sections 2.2-2.3 and Section 5 (para 3) of Jianmin Ji (arXiv:2611.12300):
  ground propositional fluents, literals, unsimplified syntactic fluent sets `Fl(φ)`,
  literal-headed causal rules `h ⇐ ψ`, causal reduct `T^I`, causal explanation `CE(T)`,
  and disjoint / read-only reduct decomposition theorems consuming `ConstellationCore.CertComb`.
-/
import ActionCert.Spec.SecuritySpec

namespace ActionCert.Syntax

open ConstellationCore
open ConstellationCore.CertComb
open ActionCert.Spec

abbrev Fluent := Nat
abbrev ActionId := Nat
abbrev ModId := Nat

/-- A propositional literal on a ground fluent (`pos = true` for `f`, `pos = false` for `¬f`). -/
structure Lit where
  fluent : Fluent
  pos : Bool
  deriving Repr, DecidableEq, BEq

def Lit.neg (l : Lit) : Lit :=
  ⟨l.fluent, !l.pos⟩

/-- Head of a literal-headed causal rule: either a literal `ℓ` or falsum `⊥`. -/
inductive Head where
  | lit (l : Lit)
  | bot
  deriving Repr, DecidableEq, BEq

/-- Ground propositional formula over fluent atoms. -/
inductive Formula where
  | top
  | bot
  | atom (f : Fluent)
  | neg (φ : Formula)
  | and (φ ψ : Formula)
  | or (φ ψ : Formula)
  deriving Repr, DecidableEq, BEq

/-- Convenient literal-to-formula coercion. -/
def Formula.ofLit (l : Lit) : Formula :=
  if l.pos then Formula.atom l.fluent else Formula.neg (Formula.atom l.fluent)

/-- Total Boolean valuation over fluent identifiers. -/
abbrev Valuation := Fluent → Bool

/-- Classical satisfaction `I ⊨ φ` (executable Boolean evaluator). -/
def Formula.eval (v : Valuation) : Formula → Bool
  | Formula.top => true
  | Formula.bot => false
  | Formula.atom f => v f
  | Formula.neg φ => !(φ.eval v)
  | Formula.and φ ψ => φ.eval v && ψ.eval v
  | Formula.or φ ψ => φ.eval v || ψ.eval v

/-- Unsimplified syntactic fluent set `Fl(φ)` (Sec. 4.3: checked as written, not simplified). -/
def Formula.fluents : Formula → List Fluent
  | Formula.top => []
  | Formula.bot => []
  | Formula.atom f => [f]
  | Formula.neg φ => φ.fluents
  | Formula.and φ ψ => φ.fluents ++ ψ.fluents
  | Formula.or φ ψ => φ.fluents ++ ψ.fluents

/-- A literal-headed causal rule `head ⇐ body`. -/
structure CausalRule where
  head : Head
  body : Formula
  deriving Repr, DecidableEq, BEq

abbrev CausalTheory := List CausalRule

/-! ### Constructive List & Domain Helpers (Zero `Classical.choice`, Zero `Quot.sound`) -/

def containsNat (xs : List Nat) (x : Nat) : Bool :=
  xs.any (fun y => decide (y = x))

def listsDisjoint (xs ys : List Nat) : Bool :=
  checkAll (fun x => !(containsNat ys x)) xs

def listSubset (xs ys : List Nat) : Bool :=
  checkAll (fun x => containsNat ys x) xs

def overrideOn (dom : List Fluent) (base patch : Valuation) : Valuation :=
  fun f => if containsNat dom f then patch f else base f

def applyLits (base : Valuation) : List Lit → Valuation
  | [] => base
  | l :: rest =>
    fun f => if decide (f = l.fluent) then l.pos else applyLits base rest f

theorem any_eq_true_iff {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.any p = true ↔ ∃ x, x ∈ xs ∧ p x = true
  | [] => ⟨fun h => Bool.noConfusion h, fun ⟨_, hx, _⟩ => by cases hx⟩
  | hd :: tl => by
    constructor
    · intro h
      have h' : (p hd || tl.any p) = true := h
      cases bool_or_cases h' with
      | inl hhd => exact ⟨hd, List.Mem.head tl, hhd⟩
      | inr htl =>
        match (any_eq_true_iff p tl).mp htl with
        | ⟨x, hx, hpx⟩ => exact ⟨x, List.Mem.tail hd hx, hpx⟩
    · intro ⟨x, hx, hpx⟩
      show (p hd || tl.any p) = true
      cases hx with
      | head => rw [hpx]; rfl
      | tail _ hmem =>
        have htl : tl.any p = true := (any_eq_true_iff p tl).mpr ⟨x, hmem, hpx⟩
        rw [htl]
        cases p hd <;> rfl

theorem any_eq_false_iff {α : Type} (p : α → Bool) (xs : List α) :
    xs.any p = false ↔ ∀ x, x ∈ xs → p x = false := by
  constructor
  · intro h x hx
    cases hpx : p x with
    | false => rfl
    | true =>
      have ht : xs.any p = true := (any_eq_true_iff p xs).mpr ⟨x, hx, hpx⟩
      rw [h] at ht
      exact Bool.noConfusion ht
  · intro hall
    cases h : xs.any p with
    | false => rfl
    | true =>
      match (any_eq_true_iff p xs).mp h with
      | ⟨x, hx, hpx⟩ =>
        have hf := hall x hx
        rw [hf] at hpx
        exact Bool.noConfusion hpx

theorem containsNat_iff (xs : List Nat) (x : Nat) :
    containsNat xs x = true ↔ x ∈ xs := by
  unfold containsNat
  constructor
  · intro h
    match (any_eq_true_iff (fun y => decide (y = x)) xs).mp h with
    | ⟨y, hy, heq⟩ =>
      have hxy : y = x := of_decide_eq_true heq
      rw [← hxy]
      exact hy
  · intro hx
    exact (any_eq_true_iff (fun y => decide (y = x)) xs).mpr ⟨x, hx, decide_eq_true rfl⟩

theorem containsNat_false_iff (xs : List Nat) (x : Nat) :
    containsNat xs x = false ↔ x ∉ xs := by
  constructor
  · intro hf hx
    have ht : containsNat xs x = true := (containsNat_iff xs x).mpr hx
    rw [hf] at ht
    exact Bool.noConfusion ht
  · intro hnot
    exact bool_eq_false_of_not_true (fun ht => hnot ((containsNat_iff xs x).mp ht))

theorem listsDisjoint_iff (xs ys : List Nat) :
    listsDisjoint xs ys = true ↔ ∀ x, x ∈ xs → x ∉ ys := by
  unfold listsDisjoint
  constructor
  · intro h x hx
    have hnb : (!(containsNat ys x)) = true := checkAll_sound _ xs h x hx
    cases hc : containsNat ys x with
    | true => rw [hc] at hnb; exact Bool.noConfusion hnb
    | false => exact (containsNat_false_iff ys x).mp hc
  · intro hall
    apply checkAll_complete
    intro x hx
    have hf : containsNat ys x = false := (containsNat_false_iff ys x).mpr (hall x hx)
    rw [hf]
    rfl

theorem listSubset_iff (xs ys : List Nat) :
    listSubset xs ys = true ↔ ∀ x, x ∈ xs → x ∈ ys := by
  unfold listSubset
  constructor
  · intro h x hx
    exact (containsNat_iff ys x).mp (checkAll_sound _ xs h x hx)
  · intro hall
    apply checkAll_complete
    intro x hx
    exact (containsNat_iff ys x).mpr (hall x hx)

theorem mem_append_iff {α : Type} (xs ys : List α) (x : α) :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil =>
    exact ⟨Or.inr, fun h => match h with | Or.inl hx => by cases hx | Or.inr hy => hy⟩
  | cons hd tl ih =>
    constructor
    · intro h
      cases h with
      | head => exact Or.inl (List.Mem.head tl)
      | tail _ htl =>
        cases ih.mp htl with
        | inl h1 => exact Or.inl (List.Mem.tail hd h1)
        | inr h2 => exact Or.inr h2
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | head => exact List.Mem.head (tl ++ ys)
        | tail _ htl => exact List.Mem.tail hd (ih.mpr (Or.inl htl))
      | inr h2 => exact List.Mem.tail hd (ih.mpr (Or.inr h2))

theorem mem_map_iff {α β : Type} (f : α → β) (xs : List α) (y : β) :
    y ∈ xs.map f ↔ ∃ x, x ∈ xs ∧ f x = y := by
  induction xs with
  | nil =>
    exact ⟨(fun h => by cases h), (fun ⟨_, hx, _⟩ => by cases hx)⟩
  | cons hd tl ih =>
    constructor
    · intro h
      cases h with
      | head => exact ⟨hd, List.Mem.head tl, rfl⟩
      | tail _ htl =>
        match ih.mp htl with
        | ⟨x, hx, hfx⟩ => exact ⟨x, List.Mem.tail hd hx, hfx⟩
    · intro ⟨x, hx, hfx⟩
      cases hx with
      | head => rw [← hfx]; exact List.Mem.head (tl.map f)
      | tail _ htl => exact List.Mem.tail (f hd) (ih.mpr ⟨x, htl, hfx⟩)

theorem mem_filter_iff {α : Type} (p : α → Bool) (xs : List α) (x : α) :
    x ∈ xs.filter p ↔ x ∈ xs ∧ p x = true := by
  induction xs with
  | nil =>
    exact ⟨(fun h => by cases h), (fun ⟨hx, _⟩ => by cases hx)⟩
  | cons hd tl ih =>
    unfold List.filter
    cases hphd : p hd with
    | true =>
      show x ∈ hd :: tl.filter p ↔ _
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head tl, hphd⟩
        | tail _ htl =>
          have ⟨h1, h2⟩ := ih.mp htl
          exact ⟨List.Mem.tail hd h1, h2⟩
      · intro ⟨hmem, hpx⟩
        cases hmem with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail hd (ih.mpr ⟨htl, hpx⟩)
    | false =>
      show x ∈ tl.filter p ↔ _
      constructor
      · intro h
        have ⟨h1, h2⟩ := ih.mp h
        exact ⟨List.Mem.tail hd h1, h2⟩
      · intro ⟨hmem, hpx⟩
        cases hmem with
        | head => rw [hphd] at hpx; exact Bool.noConfusion hpx
        | tail _ htl => exact ih.mpr ⟨htl, hpx⟩

theorem agreeOn_refl {α β : Type} (dom : List α) (v : α → β) : AgreeOn dom v v :=
  fun _ _ => rfl

theorem agreeOn_symm {α β : Type} {dom : List α} {u v : α → β} (h : AgreeOn dom u v) :
    AgreeOn dom v u :=
  fun x hx => (h x hx).symm

theorem agreeOn_trans {α β : Type} {dom : List α} {u v w : α → β}
    (h1 : AgreeOn dom u v) (h2 : AgreeOn dom v w) : AgreeOn dom u w :=
  fun x hx => Eq.trans (h1 x hx) (h2 x hx)

theorem agreeOn_sub {α β : Type} {d1 d2 : List α} {u v : α → β}
    (hsub : ∀ x, x ∈ d1 → x ∈ d2) (h : AgreeOn d2 u v) : AgreeOn d1 u v :=
  fun x hx => h x (hsub x hx)

theorem overrideOn_mem (dom : List Fluent) (base patch : Valuation) {f : Fluent} (hf : f ∈ dom) :
    overrideOn dom base patch f = patch f := by
  unfold overrideOn
  rw [(containsNat_iff dom f).mpr hf]
  rfl

theorem overrideOn_not_mem (dom : List Fluent) (base patch : Valuation) {f : Fluent} (hf : f ∉ dom) :
    overrideOn dom base patch f = base f := by
  unfold overrideOn
  rw [(containsNat_false_iff dom f).mpr hf]
  rfl

/-! ### Formula Congruence & Literal-Headed Causal Explanation (`CE(T)`) -/

theorem Formula.eval_congr_on_fluents (φ : Formula) (u v : Valuation)
    (h : AgreeOn φ.fluents u v) : φ.eval u = φ.eval v := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom f => exact h f (List.Mem.head [])
  | neg ψ ih =>
    show (!(ψ.eval u)) = (!(ψ.eval v))
    rw [ih h]
  | and ψ1 ψ2 ih1 ih2 =>
    show (ψ1.eval u && ψ2.eval u) = (ψ1.eval v && ψ2.eval v)
    have h1 : AgreeOn ψ1.fluents u v := fun f hf => h f ((mem_append_iff _ _ f).mpr (Or.inl hf))
    have h2 : AgreeOn ψ2.fluents u v := fun f hf => h f ((mem_append_iff _ _ f).mpr (Or.inr hf))
    rw [ih1 h1, ih2 h2]
  | or ψ1 ψ2 ih1 ih2 =>
    show (ψ1.eval u || ψ2.eval u) = (ψ1.eval v || ψ2.eval v)
    have h1 : AgreeOn ψ1.fluents u v := fun f hf => h f ((mem_append_iff _ _ f).mpr (Or.inl hf))
    have h2 : AgreeOn ψ2.fluents u v := fun f hf => h f ((mem_append_iff _ _ f).mpr (Or.inr hf))
    rw [ih1 h1, ih2 h2]

theorem Formula.eval_ofLit (v : Valuation) (l : Lit) :
    (Formula.ofLit l).eval v = (v l.fluent == l.pos) := by
  unfold Formula.ofLit
  cases hpos : l.pos with
  | true =>
    show v l.fluent = (v l.fluent == true)
    cases v l.fluent <;> rfl
  | false =>
    show (!(v l.fluent)) = (v l.fluent == false)
    cases v l.fluent <;> rfl

/-- Executable causal reduct check: `⊥ ∈ T^I`. -/
def reductHasBot (T : CausalTheory) (I : Valuation) : Bool :=
  T.any (fun r => decide (r.head = Head.bot) && r.body.eval I)

/-- Executable causal reduct check: `ℓ ∈ T^I`. -/
def reductHasLit (T : CausalTheory) (I : Valuation) (l : Lit) : Bool :=
  T.any (fun r => decide (r.head = Head.lit l) && r.body.eval I)

/-- Executable atom explanation check: `⟨f, I f⟩ ∈ T^I` and `⟨f, !(I f)⟩ ∉ T^I`. -/
def isExplainedAtom (T : CausalTheory) (I : Valuation) (f : Fluent) : Bool :=
  reductHasLit T I ⟨f, I f⟩ && !(reductHasLit T I ⟨f, !(I f)⟩)

/-- Executable causal explanation checker `I ∈ CE(T)` over finite domain `dom` (Sec. 5, para 3). -/
def isCE (dom : List Fluent) (T : CausalTheory) (I : Valuation) : Bool :=
  !(reductHasBot T I) && checkAll (isExplainedAtom T I) dom

/-- Propositional causal explanation predicate `I ∈ CE(T)` over domain `dom`. -/
def IsCE (dom : List Fluent) (T : CausalTheory) (I : Valuation) : Prop :=
  (∀ r, r ∈ T → r.head = Head.bot → r.body.eval I = false) ∧
  (∀ f, f ∈ dom →
    (∃ r, r ∈ T ∧ r.head = Head.lit ⟨f, I f⟩ ∧ r.body.eval I = true) ∧
    (∀ r, r ∈ T → r.head = Head.lit ⟨f, !(I f)⟩ → r.body.eval I = false))

theorem reductHasBot_eq_false_iff (T : CausalTheory) (I : Valuation) :
    reductHasBot T I = false ↔ ∀ r, r ∈ T → r.head = Head.bot → r.body.eval I = false := by
  unfold reductHasBot
  rw [any_eq_false_iff]
  constructor
  · intro h r hr hhead
    have h1 := h r hr
    rw [hhead, decide_eq_true rfl] at h1
    exact h1
  · intro h r hr
    cases hhead : r.head with
    | lit _ => rfl
    | bot =>
      rw [decide_eq_true rfl]
      exact h r hr hhead

theorem reductHasLit_eq_true_iff (T : CausalTheory) (I : Valuation) (l : Lit) :
    reductHasLit T I l = true ↔ ∃ r, r ∈ T ∧ r.head = Head.lit l ∧ r.body.eval I = true := by
  unfold reductHasLit
  rw [any_eq_true_iff]
  constructor
  · intro ⟨r, hr, hrb⟩
    have hh : decide (r.head = Head.lit l) = true := bool_and_left hrb
    have hb : r.body.eval I = true := bool_and_right hrb
    exact ⟨r, hr, of_decide_eq_true hh, hb⟩
  · intro ⟨r, hr, hh, hb⟩
    refine ⟨r, hr, ?_⟩
    rw [hh, decide_eq_true rfl, hb]
    rfl

theorem reductHasLit_eq_false_iff (T : CausalTheory) (I : Valuation) (l : Lit) :
    reductHasLit T I l = false ↔ ∀ r, r ∈ T → r.head = Head.lit l → r.body.eval I = false := by
  constructor
  · intro hf r hr hh
    cases hb : r.body.eval I with
    | false => rfl
    | true =>
      have ht : reductHasLit T I l = true :=
        (reductHasLit_eq_true_iff T I l).mpr ⟨r, hr, hh, hb⟩
      rw [hf] at ht
      exact Bool.noConfusion ht
  · intro hall
    exact bool_eq_false_of_not_true fun ht => by
      match (reductHasLit_eq_true_iff T I l).mp ht with
      | ⟨r, hr, hh, hb⟩ =>
        have hf := hall r hr hh
        rw [hf] at hb
        exact Bool.noConfusion hb

/-- Soundness and completeness bridge between executable `isCE` and declarative `IsCE`. -/
theorem isCE_iff_IsCE (dom : List Fluent) (T : CausalTheory) (I : Valuation) :
    isCE dom T I = true ↔ IsCE dom T I := by
  unfold isCE IsCE
  constructor
  · intro h
    have hnb : (!(reductHasBot T I)) = true := bool_and_left h
    have hall : checkAll (isExplainedAtom T I) dom = true := bool_and_right h
    have hbot : reductHasBot T I = false := by
      cases hb : reductHasBot T I with
      | false => rfl
      | true => rw [hb] at hnb; exact Bool.noConfusion hnb
    refine ⟨(reductHasBot_eq_false_iff T I).mp hbot, ?_⟩
    intro f hf
    have he : isExplainedAtom T I f = true := checkAll_sound _ dom hall f hf
    have hpos : reductHasLit T I ⟨f, I f⟩ = true := bool_and_left he
    have hnegb : (!(reductHasLit T I ⟨f, !(I f)⟩)) = true := bool_and_right he
    have hneg : reductHasLit T I ⟨f, !(I f)⟩ = false := by
      cases hn : reductHasLit T I ⟨f, !(I f)⟩ with
      | false => rfl
      | true => rw [hn] at hnegb; exact Bool.noConfusion hnegb
    exact ⟨(reductHasLit_eq_true_iff T I _).mp hpos, (reductHasLit_eq_false_iff T I _).mp hneg⟩
  · intro ⟨hbot, hatoms⟩
    have hbf : reductHasBot T I = false := (reductHasBot_eq_false_iff T I).mpr hbot
    have hall : checkAll (isExplainedAtom T I) dom = true := by
      apply checkAll_complete
      intro f hf
      have ⟨hpos, hneg⟩ := hatoms f hf
      unfold isExplainedAtom
      rw [(reductHasLit_eq_true_iff T I _).mpr hpos, (reductHasLit_eq_false_iff T I _).mpr hneg]
      rfl
    rw [hbf, hall]
    rfl

/-! ### Theory Support & Reduct Separation Theorems (Core Engine for T1, T3, T4, T5) -/

/-- All fluents in bodies of `T` belong to `dom`. -/
def TheoryBodiesIn (dom : List Fluent) (T : CausalTheory) : Prop :=
  ∀ r, r ∈ T → ∀ f, f ∈ r.body.fluents → f ∈ dom

/-- All literal heads of `T` belong to `dom`. -/
def TheoryHeadsIn (dom : List Fluent) (T : CausalTheory) : Prop :=
  ∀ r, r ∈ T → ∀ l, r.head = Head.lit l → l.fluent ∈ dom

/-- Theory `T` has no `⊥` constraints. -/
def TheoryNoBot (T : CausalTheory) : Prop :=
  ∀ r, r ∈ T → r.head ≠ Head.bot

/-- Causal explanation depends only on the set of rules (invariant under rule permutation/duplication). -/
theorem IsCE_congr_rules {dom1 dom2 : List Fluent} {T1 T2 : CausalTheory} {I : Valuation}
    (hdom : SameElems dom1 dom2) (hrules : SameElems T1 T2) :
    IsCE dom1 T1 I ↔ IsCE dom2 T2 I := by
  constructor
  · intro ⟨hbot, hat⟩
    refine ⟨fun r hr hh => hbot r ((hrules r).mpr hr) hh, ?_⟩
    intro f hf
    have ⟨⟨r, hr, hh, hb⟩, hno⟩ := hat f ((hdom f).mpr hf)
    exact ⟨⟨r, (hrules r).mp hr, hh, hb⟩, fun r' hr' hh' => hno r' ((hrules r').mpr hr') hh'⟩
  · intro ⟨hbot, hat⟩
    refine ⟨fun r hr hh => hbot r ((hrules r).mp hr) hh, ?_⟩
    intro f hf
    have ⟨⟨r, hr, hh, hb⟩, hno⟩ := hat f ((hdom f).mp hf)
    exact ⟨⟨r, (hrules r).mpr hr, hh, hb⟩, fun r' hr' hh' => hno r' ((hrules r').mp hr') hh'⟩

/-- Causal explanation depends only on valuation values inside `dom` when all bodies lie in `dom`. -/
theorem IsCE_congr_val {dom : List Fluent} {T : CausalTheory} {u v : Valuation}
    (hbod : TheoryBodiesIn dom T) (hag : AgreeOn dom u v) :
    IsCE dom T u ↔ IsCE dom T v := by
  have hev : ∀ r, r ∈ T → r.body.eval u = r.body.eval v := fun r hr =>
    Formula.eval_congr_on_fluents r.body u v (fun f hf => hag f (hbod r hr f hf))
  constructor
  · intro ⟨hbot, hat⟩
    refine ⟨fun r hr hh => by rw [← hev r hr]; exact hbot r hr hh, ?_⟩
    intro f hf
    have hfv : u f = v f := hag f hf
    have ⟨⟨r, hr, hh, hb⟩, hno⟩ := hat f hf
    refine ⟨⟨r, hr, ?_, ?_⟩, ?_⟩
    · rw [← hfv]; exact hh
    · rw [← hev r hr]; exact hb
    · intro r' hr' hh'
      rw [← hev r' hr']
      apply hno r' hr'
      rw [hfv]
      exact hh'
  · intro ⟨hbot, hat⟩
    refine ⟨fun r hr hh => by rw [hev r hr]; exact hbot r hr hh, ?_⟩
    intro f hf
    have hfv : u f = v f := hag f hf
    have ⟨⟨r, hr, hh, hb⟩, hno⟩ := hat f hf
    refine ⟨⟨r, hr, ?_, ?_⟩, ?_⟩
    · rw [hfv]; exact hh
    · rw [hev r hr]; exact hb
    · intro r' hr' hh'
      rw [hev r' hr']
      apply hno r' hr'
      rw [← hfv]
      exact hh'

/-- Disjoint Reduct Separation: union of causal theories over disjoint head domains decomposes `CE`. -/
theorem IsCE_append_disjoint {D1 D2 : List Fluent} {T1 T2 : CausalTheory} {I : Valuation}
    (hdisj : ∀ f, f ∈ D1 → f ∉ D2)
    (hh1 : TheoryHeadsIn D1 T1) (hh2 : TheoryHeadsIn D2 T2) :
    IsCE (D1 ++ D2) (T1 ++ T2) I ↔ IsCE D1 T1 I ∧ IsCE D2 T2 I := by
  constructor
  · intro ⟨hbot, hat⟩
    constructor
    · refine ⟨fun r hr hh => hbot r ((mem_append_iff T1 T2 r).mpr (Or.inl hr)) hh, ?_⟩
      intro f hf
      have ⟨⟨r, hr, hh, hb⟩, hno⟩ := hat f ((mem_append_iff D1 D2 f).mpr (Or.inl hf))
      cases (mem_append_iff T1 T2 r).mp hr with
      | inl hr1 =>
        exact ⟨⟨r, hr1, hh, hb⟩, fun r' hr' hh' => hno r' ((mem_append_iff T1 T2 r').mpr (Or.inl hr')) hh'⟩
      | inr hr2 =>
        exact False.elim (hdisj f hf (hh2 r hr2 _ hh))
    · refine ⟨fun r hr hh => hbot r ((mem_append_iff T1 T2 r).mpr (Or.inr hr)) hh, ?_⟩
      intro f hf
      have ⟨⟨r, hr, hh, hb⟩, hno⟩ := hat f ((mem_append_iff D1 D2 f).mpr (Or.inr hf))
      cases (mem_append_iff T1 T2 r).mp hr with
      | inl hr1 =>
        exact False.elim (hdisj f (hh1 r hr1 _ hh) hf)
      | inr hr2 =>
        exact ⟨⟨r, hr2, hh, hb⟩, fun r' hr' hh' => hno r' ((mem_append_iff T1 T2 r').mpr (Or.inr hr')) hh'⟩
  · intro ⟨⟨hb1, ha1⟩, ⟨hb2, ha2⟩⟩
    constructor
    · intro r hr hh
      cases (mem_append_iff T1 T2 r).mp hr with
      | inl hr1 => exact hb1 r hr1 hh
      | inr hr2 => exact hb2 r hr2 hh
    · intro f hf
      cases (mem_append_iff D1 D2 f).mp hf with
      | inl hf1 =>
        have ⟨⟨r, hr, hh, hb⟩, hno⟩ := ha1 f hf1
        refine ⟨⟨r, (mem_append_iff T1 T2 r).mpr (Or.inl hr), hh, hb⟩, ?_⟩
        intro r' hr' hh'
        cases (mem_append_iff T1 T2 r').mp hr' with
        | inl hr1 => exact hno r' hr1 hh'
        | inr hr2 => exact False.elim (hdisj f hf1 (hh2 r' hr2 _ hh'))
      | inr hf2 =>
        have ⟨⟨r, hr, hh, hb⟩, hno⟩ := ha2 f hf2
        refine ⟨⟨r, (mem_append_iff T1 T2 r).mpr (Or.inr hr), hh, hb⟩, ?_⟩
        intro r' hr' hh'
        cases (mem_append_iff T1 T2 r').mp hr' with
        | inl hr1 => exact False.elim (hdisj f (hh1 r' hr1 _ hh') hf2)
        | inr hr2 => exact hno r' hr2 hh'

end ActionCert.Syntax
