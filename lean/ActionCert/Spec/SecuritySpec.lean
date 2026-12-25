/-
  ActionCert.Spec.SecuritySpec — Tier-1 Normative Specification Surface (`<= 5.0%` Project LOC)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Defines independent declarative security and semantic contracts for Reconfigurable Action
  Theories (RAT, Jianmin Ji, arXiv:2611.12300):
    T1: Fixed-module transition & trace equivalence (Prop. 1 & Cor. 1)
    T2: Acyclic static closure & next-configuration uniqueness (Props. 2 & 3)
    T3: Independent module extension projection preservation (Def. 5, Lem. 1, Thm. 1)
    T4: Read-only shared-interface extension preservation (Thm. 2)
    T5: Jointly independent load-order commutativity (Thm. 3)
    T6: Bounded horizon causal-theory translation bijection (Def. 6, Thm. 5, Cors. 2-3)
    H2: Protocol reachability invariance, pairwise compatibility & WireJson LF hygiene
-/
import Vendor.ConstellationCoreSingle

namespace ActionCert.Spec

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.WireJson

/-- Two valuations agree pointwise on every symbol in a finite domain list `dom`. -/
def AgreeOn {α β : Type} (dom : List α) (u v : α → β) : Prop :=
  ∀ x, x ∈ dom → u x = v x

/-- Two finite lists contain the same elements (set extensionality without `Quot.sound`). -/
def SameElems {α : Type} (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs ↔ x ∈ ys

/-- T1 (Prop. 1 / Cor. 1): Non-reconfiguring RAT transitions coincide with ordinary `D[K]` steps. -/
def FixedModuleEquivSpec {Cfg Mod St Act : Type}
    (modOf : Cfg → Mod) (stateOf : Cfg → St)
    (ratStep : Cfg → Act → Cfg → Prop)
    (ordStep : Mod → St → Act → St → Prop) (a : Act) : Prop :=
  ∀ c1 c2, ratStep c1 a c2 ↔ (modOf c2 = modOf c1 ∧ ordStep (modOf c1) (stateOf c1) a (stateOf c2))

/-- T2 (Prop. 2): Static closure admits at most one state on domain `dom`. -/
def UniqueClosureSpec {α β : Type} (dom : List α) (inCl : (α → β) → Prop) : Prop :=
  ∀ s1 s2, inCl s1 → inCl s2 → AgreeOn dom s1 s2

/-- T2 (Prop. 3): Next-configuration uniqueness for an enabled action on target domain `dom`. -/
def UniqueSuccessorSpec {α β : Type} (dom : List α) (isSucc : (α → β) → Prop) : Prop :=
  ∀ s1 s2, isSucc s1 → isSucc s2 → AgreeOn dom s1 s2

/-- T3 / T4 (Thms. 1 & 2): Extended successor projection onto `F0` equals base successor set. -/
def ProjectionPreservedSpec {α β : Type} (F0 : List α)
    (extSucc baseSucc : (α → β) → Prop) : Prop :=
  ∀ v, (∃ w, extSucc w ∧ AgreeOn F0 w v) ↔ baseSucc v

/-- T5 (Thm. 3): Loading modules `M;N` and `N;M` yields the same nonempty final state set on `dom`. -/
def LoadOrderCommutesSpec {α β : Type} (dom : List α)
    (postMN postNM : (α → β) → Prop) : Prop :=
  (∀ w, (∃ w', postMN w' ∧ AgreeOn dom w' w) ↔ (∃ w', postNM w' ∧ AgreeOn dom w' w)) ∧
  (∃ w, postMN w)

/-- T6 (Thm. 5): Exact bijection between `h`-step RAT executions and decoded `CE(Gamma_h)` models. -/
def CausalTranslationBijectionSpec {Trace Interp : Type}
    (isRatExec : Trace → Prop)
    (isGammaCE : Interp → Prop)
    (decodesTo : Interp → Trace → Prop) : Prop :=
  ∀ tr, isRatExec tr ↔ ∃ J, isGammaCE J ∧ decodesTo J tr

/-- Protocol invariant preservation across all reachable RAT configurations (`ConstellationCore.Protocol`). -/
def ReachableInvariantSpec {S : Type} (sys : TransSys S) (Inv : S → Prop) : Prop :=
  ∀ s, Reachable sys s → Inv s

/-- Pairwise non-interference over an indexed module list (`ConstellationCore.PairwiseWitness`). -/
def PairwiseNonInterferenceSpec {α : Type} (Rel : α → α → Prop) (xs : List α) : Prop :=
  ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → Rel xs[i] xs[j]

/-- Deterministic golden-vector JSON string escaping emits zero raw CR or LF bytes. -/
def WireJsonLfSafeSpec : Prop :=
  ∀ cs : List Char, noRawCrLfChars (escapeJsonChars cs) = true

end ActionCert.Spec
