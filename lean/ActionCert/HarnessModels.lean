/-
ActionCert — Four Executable Agent Harness Models & Polynomial-Time Extension Checker
Paper: arXiv:2611.12300 (Section 7.1: DeepSeek, Pi, OpenHands; + Connectome Harness2)
Pure-Init Lean 4.37.0 | ZERO Mathlib | ZERO Classical.choice | ZERO Quot.sound
-/
import ActionCert.CausalTranslation

namespace ActionCert.HarnessModels

open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open ConstellationCore.WireJson
open ActionCert.Spec
open ActionCert.Syntax
open ActionCert.Semantics
open ActionCert.FixedAndUnique
open ActionCert.Preservation
open ActionCert.Commutativity
open ActionCert.CausalTranslation

/-! ### Decidable Finite-State Step Verifier (`ratStepBool`) -/

/-- Decidable check for `Y ∈ combinedInit R c.active c'.active c.state`. -/
def memLitList (Y : List Lit) : List (List Lit) → Bool
  | [] => false
  | x :: xs => decide (x = Y) || memLitList Y xs

theorem memLitList_sound (Y : List Lit) : ∀ (xs : List (List Lit)), memLitList Y xs = true → Y ∈ xs
  | [], h => Bool.noConfusion h
  | x :: xs, h => by
    unfold memLitList at h
    cases bool_or_cases h with
    | inl heq =>
      rw [of_decide_eq_true heq]
      exact List.Mem.head xs
    | inr htl =>
      exact List.Mem.tail x (memLitList_sound Y xs htl)

/-- Executable single-step RAT transition verifier for finite ground harness states. -/
def ratStepBool (R : RATSystem) (c : RATConfig) (a : Action) (c' : RATConfig) (Y : List Lit) : Bool :=
  let D := activeDesc R c.active
  let D' := activeDesc R c'.active
  isCE D.sig.allFluents (stateTheoryDesc D c.state) c.state &&
  isCE D'.sig.allFluents (stateTheoryDesc D' c'.state) c'.state &&
  isEnabledRAT R c.active a c.state &&
  decide (c'.active = nextModules c.active a) &&
  memLitList Y (combinedInit R c.active c'.active c.state) &&
  isCE D'.sig.allFluents (singleStepTheory R c.active c.state a c'.active Y) c'.state

theorem ratStepBool_sound (R : RATSystem) (c : RATConfig) (a : Action) (c' : RATConfig) (Y : List Lit)
    (h : ratStepBool R c a c' Y = true) : ratStep R c a c' := by
  unfold ratStepBool at h
  have h12345 := bool_and_left h
  have h6 := bool_and_right h
  have h1234 := bool_and_left h12345
  have h5 := bool_and_right h12345
  have h123 := bool_and_left h1234
  have h4 := bool_and_right h1234
  have h12 := bool_and_left h123
  have h3 := bool_and_right h123
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  exact ⟨⟨agreeOn_refl _ _, (isCE_iff_IsCE _ _ _).mp h1⟩,
         ⟨agreeOn_refl _ _, (isCE_iff_IsCE _ _ _).mp h2⟩,
         h3,
         of_decide_eq_true h4,
         Y,
         memLitList_sound Y _ h5,
         (isCE_iff_IsCE _ _ _).mp h6⟩

/-- Valuation constructed from an explicit list of `true` fluent IDs. -/
def valOfTrue (trues : List Fluent) : Valuation :=
  fun f => containsNat trues f

/-! ### Polynomial-Time Extension & Commutativity Checker (`checkRatExtension`) -/

inductive ExtensionVerdict where
  | independent
  | readOnly
  | rejected
  deriving DecidableEq, Repr

/-- Disjointness of two `List Nat` via `ConstellationCore.CertComb.checkAll`. -/
def listDisjointNat (xs ys : List Nat) : Bool :=
  checkAll (fun x => !(containsNat ys x)) xs

/-- Disjointness of two `List Action` via `ConstellationCore.CertComb.checkAll`. -/
def listDisjointAct (xs ys : List Action) : Bool :=
  checkAll (fun a => !(containsAct ys a)) xs

/-- Syntactic check that a static law has head strictly in `allowedHeads` (never `⊥`). -/
def staticHeadIn (allowedHeads : List Fluent) (r : StaticLaw) : Bool :=
  match r.head with
  | Head.bot => false
  | Head.lit l => containsNat allowedHeads l.fluent

/-- Syntactic check that a static law never heads a basic fluent. -/
def checkNoBasicStaticHeads (D : ActionDesc) : Bool :=
  checkAll (fun r => match r.head with
    | Head.bot => true
    | Head.lit l => !(containsNat D.sig.basicFluents l.fluent)) D.staticLaws

theorem checkNoBasicStaticHeads_sound (D : ActionDesc)
    (h : checkNoBasicStaticHeads D = true) : NoBasicStaticHeads D := by
  intro r hr l hh hmem
  have hp := checkAll_sound _ D.staticLaws h r hr
  rw [hh] at hp; dsimp only at hp
  have hc := (containsNat_iff D.sig.basicFluents l.fluent).mpr hmem
  rw [hc] at hp
  exact Bool.noConfusion hp

/-- Helper: every singleton literal assignment `[⟨f, b⟩]` is a complete consistent assignment to `[f]`. -/
private theorem completeLitList_singleton (f : Fluent) (b : Bool) :
    CompleteLitList [f] [⟨f, b⟩] := by
  refine ⟨?_, ?_⟩
  · intro l hl
    cases hl with
    | head => exact List.Mem.head []
    | tail _ h1 => cases h1
  · intro g hg
    have hgf : g = f := by cases hg with | head => rfl | tail _ h1 => cases h1
    rw [hgf]
    cases b with
    | true =>
      exact Or.inl ⟨List.Mem.head [], fun hmem => by
        cases hmem with
        | tail _ h1 => cases h1⟩
    | false =>
      exact Or.inr ⟨List.Mem.head [], fun hmem => by
        cases hmem with
        | tail _ h1 => cases h1⟩

/-- Executable literal membership check for `CompleteLitList`. -/
def containsLit (Y : List Lit) (l : Lit) : Bool :=
  Y.any (fun x => decide (x = l))

/-- Polynomial-time executable check for `CompleteLitList dom Y`. -/
def checkCompleteLitList (dom : List Fluent) (Y : List Lit) : Bool :=
  checkAll (fun l => containsNat dom l.fluent) Y &&
  checkAll (fun f =>
    let hasT := containsLit Y ⟨f, true⟩
    let hasF := containsLit Y ⟨f, false⟩
    (hasT && !hasF) || (!hasT && hasF)) dom

/-- Polynomial-time syntactic stratification check: for each `q = qOrd[i]`, every static law
    heading `q` uses only fluents in `baseAllowed ++ qOrd.take i` (and no `⊥` heads). -/
def checkStratifiedOrderAux (laws : List StaticLaw) (allowed : List Fluent) : List Fluent → Bool
  | [] => true
  | q :: rest =>
    checkAll (fun r =>
      match r.head with
      | Head.bot => false
      | Head.lit l =>
        if decide (l.fluent = q) then listSubset r.cond.fluents allowed else true) laws &&
    checkStratifiedOrderAux laws (q :: allowed) rest

def checkStratifiedOrder (laws : List StaticLaw) (baseAllowed qOrd : List Fluent) : Bool :=
  checkStratifiedOrderAux laws baseAllowed qOrd

/-- Kahn-peeling helper: fluent `f` is resolved if every literal-headed static law for `f`
    references only fluents already in `resolved`. -/
def staticDepsResolved (laws : List StaticLaw) (resolved : List Fluent) (f : Fluent) : Bool :=
  checkAll (fun r =>
    match r.head with
    | Head.bot => true
    | Head.lit l =>
      if decide (l.fluent = f) then listSubset r.cond.fluents resolved else true) laws

def checkStaticAcyclicLoop (laws : List StaticLaw) : Nat → List Fluent → List Fluent → Bool
  | 0, _, remaining => remaining.isEmpty
  | fuel + 1, resolved, remaining =>
    if remaining.isEmpty then true
    else
      let ready := remaining.filter (staticDepsResolved laws resolved)
      if ready.isEmpty then false
      else
        let nextRem := remaining.filter (fun f => !(containsNat ready f))
        checkStaticAcyclicLoop laws fuel (ready ++ resolved) nextRem

/-- Polynomial-time Kahn topological check that literal-headed static laws of `D` are acyclic
    (rejects self-loops and multi-node cycles such as `50 <-> 51`). -/
def checkStaticAcyclic (D : ActionDesc) : Bool :=
  let nodes := D.sig.allFluents
  checkStaticAcyclicLoop D.staticLaws (nodes.length + 1) [] nodes

/-- Syntactic polynomial-time checker for Definition 5 (Independent Extension) over a reference
    state `sRef`, enforcing static acyclicity and `CompleteLitList` initialization. -/
def checkIndependentExt (R : RATSystem) (K : List ModId) (m : ModId) (sRef : Valuation) : Bool :=
  let DK := activeDesc R K
  let M := R.modOf m
  !(containsNat K m) &&
  checkWellFormedDesc DK &&
  checkWellFormedDesc M.desc &&
  checkStaticAcyclic M.desc &&
  listDisjointNat M.desc.sig.allFluents DK.sig.allFluents &&
  listDisjointAct M.desc.sig.actions DK.sig.actions &&
  checkAll (fun r => !(decide (r.act = Action.load m))) DK.dynamicLaws &&
  !(M.initFn sRef).isEmpty &&
  checkAll (checkCompleteLitList M.desc.sig.basicFluents) (M.initFn sRef)

/-- Syntactic polynomial-time checker for Section 5.4 Conditions (i)-(iv) (Read-Only Extension)
    given candidate stratification order `qOrd` and reference state `sRef`, enforcing syntactic
    stratification (`Fl(ψ) ⊆ F0 ∪ P ∪ qOrd.take i`) and `CompleteLitList` initialization. -/
def checkReadOnlyExt (R : RATSystem) (K : List ModId) (m : ModId)
    (qOrd : List Fluent) (sRef : Valuation) : Bool :=
  let DK := activeDesc R K
  let M := R.modOf m
  let P := roPrivateBasic DK M.desc
  let Q := roPrivateDefined DK M.desc
  !(containsNat K m) &&
  checkWellFormedDesc DK &&
  checkWellFormedDesc M.desc &&
  Signature.compatible DK.sig M.desc.sig &&
  checkNoDupFluents qOrd &&
  listSubset qOrd Q &&
  listSubset Q qOrd &&
  checkAll (staticHeadIn Q) M.desc.staticLaws &&
  checkStratifiedOrder M.desc.staticLaws (DK.sig.allFluents ++ P) qOrd &&
  checkAll (fun r => containsNat P r.head.fluent) M.desc.dynamicLaws &&
  checkAll (fun r =>
    if containsAct DK.sig.actions r.act && !(r.act.isReconf)
    then decide (r.ifCond = Formula.top) else true) M.desc.dynamicLaws &&
  checkAll (fun r =>
    match r.act with
    | Action.ord aid => !(containsAct DK.sig.actions (Action.ord aid))
    | Action.load _ => true
    | Action.unload _ => true) M.desc.nonExecLaws &&
  !(M.initFn sRef).isEmpty &&
  checkAll (checkCompleteLitList P) (M.initFn sRef)

/-- Syntactic polynomial-time checker for Theorem 3 (Jointly Independent Commuting Pair). -/
def checkJointCommutativity (R : RATSystem) (K : List ModId) (m n : ModId) (sRef : Valuation) : Bool :=
  let DK := activeDesc R K
  let M := R.modOf m
  let N := R.modOf n
  !(decide (m = n)) &&
  checkIndependentExt R K m sRef &&
  checkIndependentExt R K n sRef &&
  listDisjointNat M.desc.sig.allFluents N.desc.sig.allFluents &&
  listDisjointAct M.desc.sig.actions N.desc.sig.actions &&
  checkNoBasicStaticHeads DK &&
  checkNoBasicStaticHeads M.desc &&
  checkNoBasicStaticHeads N.desc

/-- Unified polynomial-time RAT extension classifier (mirrors `python/rat_ref.py:check_rat_extension`). -/
def checkRatExtension (R : RATSystem) (K : List ModId) (m : ModId)
    (qOrd : List Fluent) (sRef : Valuation) : ExtensionVerdict :=
  if checkIndependentExt R K m sRef then ExtensionVerdict.independent
  else if checkReadOnlyExt R K m qOrd sRef then ExtensionVerdict.readOnly
  else ExtensionVerdict.rejected

/-! ### Harness 1: DeepSeek Observation-Policy Plugin (Section 7.1.1, Table 1) -/

def dsPolicyMod : ModId := 1

-- Core basic fluents: c0..c6 = 0..6 (file contents: 1,2,3,4,5,external,external-again)
-- Policy private basic fluents: seen = 7, fresh = 8
def dsC (k : Nat) : Fluent := k
def dsSeen : Fluent := 7
def dsFresh : Fluent := 8

-- Actions: read=0, edit0=1, write_k=10+k (k=0..6), ext_k=20+k (k=0..6)
def dsRead : Action := Action.ord 0
def dsEdit0 : Action := Action.ord 1
def dsWrite (k : Nat) : Action := Action.ord (10 + k)
def dsExt (k : Nat) : Action := Action.ord (20 + k)

def dsContents : List Nat := [0, 1, 2, 3, 4, 5, 6]

/-- Pairwise mutual exclusion static laws `caused ⊥ if c_i ∧ c_j` for all `i < j` in `0..6`. -/
def dsMutexLaws : List StaticLaw :=
  dsContents.flatMap (fun i =>
    (dsContents.filter (fun j => decide (i < j))).map (fun j =>
      ⟨Head.bot, Formula.and (Formula.atom i) (Formula.atom j)⟩))

/-- At-least-one static law `caused ⊥ if ¬c0 ∧ ¬c1 ∧ ... ∧ ¬c6`. -/
def dsAtLeastOneLaw : StaticLaw :=
  ⟨Head.bot,
    Formula.and (Formula.neg (Formula.atom 0))
      (Formula.and (Formula.neg (Formula.atom 1))
        (Formula.and (Formula.neg (Formula.atom 2))
          (Formula.and (Formula.neg (Formula.atom 3))
            (Formula.and (Formula.neg (Formula.atom 4))
              (Formula.and (Formula.neg (Formula.atom 5))
                (Formula.neg (Formula.atom 6)))))))⟩

def dsSetOnlyLaws (a : Action) (target : Nat) : List DynamicLaw :=
  dsContents.map (fun j =>
    { head := ⟨j, decide (j = target)⟩, ifCond := Formula.top, act := a, afterCond := Formula.top })

def dsCoreActions : List Action :=
  [dsRead, dsEdit0, Action.load dsPolicyMod, Action.unload dsPolicyMod] ++
  dsContents.map dsWrite ++ dsContents.map dsExt

def dsCoreDesc : ActionDesc :=
  { sig := { basicFluents := dsContents, definedFluents := [], actions := dsCoreActions }
    staticLaws := dsAtLeastOneLaw :: dsMutexLaws
    dynamicLaws :=
      [ { head := ⟨1, true⟩, ifCond := Formula.top, act := dsEdit0, afterCond := Formula.atom 0 },
        { head := ⟨0, false⟩, ifCond := Formula.top, act := dsEdit0, afterCond := Formula.atom 0 } ] ++
      dsContents.flatMap (fun k => dsSetOnlyLaws (dsWrite k) k) ++
      dsContents.flatMap (fun k => dsSetOnlyLaws (dsExt k) k)
    nonExecLaws := [ ⟨dsEdit0, Formula.neg (Formula.atom 0)⟩ ] }

def dsMutActions : List Action := dsEdit0 :: dsContents.map dsWrite
def dsFileActions : List Action := dsRead :: dsMutActions

def dsPolicyDesc : ActionDesc :=
  { sig := { basicFluents := [dsSeen, dsFresh], definedFluents := [],
             actions := dsFileActions ++ dsContents.map dsExt }
    staticLaws := []
    dynamicLaws :=
      dsFileActions.flatMap (fun a =>
        [ { head := ⟨dsSeen, true⟩, ifCond := Formula.top, act := a, afterCond := Formula.top },
          { head := ⟨dsFresh, true⟩, ifCond := Formula.top, act := a, afterCond := Formula.top } ]) ++
      (dsContents.map dsExt).map (fun a =>
        { head := ⟨dsFresh, false⟩, ifCond := Formula.top, act := a, afterCond := Formula.top })
    nonExecLaws :=
      dsMutActions.map (fun a =>
        ⟨a, Formula.or (Formula.neg (Formula.atom dsSeen)) (Formula.neg (Formula.atom dsFresh))⟩) }

def dsPolicyInit : List Lit := [⟨dsSeen, false⟩, ⟨dsFresh, false⟩]

def dsPolicyModule : TheoryModule :=
  { id := dsPolicyMod, desc := dsPolicyDesc, initFn := fun _ => [dsPolicyInit] }

def deepseekSys : RATSystem :=
  { core := dsCoreDesc
    modules := [dsPolicyMod]
    modOf := fun _ => dsPolicyModule }

/-- DeepSeek pairwise mutex check uses `ConstellationCore.PairwiseWitness.checkAllNatPairs`
    to confirm all 7 content fluents `c0..c6` are pairwise distinct. -/
theorem deepseek_content_atoms_distinct : NoDupFluents dsContents :=
  checkNoDupFluents_sound dsContents (by decide)

/-- **DeepSeek Stage 1 Certification:** Loading `policy` initializes `(seen=false, fresh=false)`,
    immediately rejecting unobserved `write_1` while leaving `read` enabled. -/
theorem deepseek_stage1_unobserved_write_blocked :
    let c0 : RATConfig := ⟨[], valOfTrue [0]⟩
    let c1 : RATConfig := ⟨[dsPolicyMod], valOfTrue [0]⟩
    ratStep deepseekSys c0 (Action.load dsPolicyMod) c1 ∧
    isEnabledRAT deepseekSys [dsPolicyMod] (dsWrite 1) c1.state = false ∧
    isEnabledRAT deepseekSys [dsPolicyMod] dsRead c1.state = true :=
  ⟨ratStepBool_sound deepseekSys ⟨[], valOfTrue [0]⟩ (Action.load dsPolicyMod)
     ⟨[dsPolicyMod], valOfTrue [0]⟩ dsPolicyInit (by decide),
   by decide,
   by decide⟩

/-- **DeepSeek Table 1 Full 7-Stage Certified Trace (`arXiv:2611.12300` Sec. 7.1.1):**
    1. `load(policy)` -> `write_1` blocked;
    2. `read` -> `edit0` (`c0 -> c1`);
    3. `ext_5` (`c5`, `fresh=false`) -> `write_2` blocked;
    4. `read` (`fresh=true`) -> `write_2` (`c2`);
    5. `unload(policy)` -> `ext_6` (`c6`) -> `write_3` succeeds without policy;
    6. `load(policy)` (resets `seen=false, fresh=false`) -> `write_4` blocked;
    7. `read` -> `write_4` (`c4`). -/
theorem deepseek_table1_full_7stage_certified :
    let s0 := valOfTrue [0]
    let s1 := valOfTrue [0, dsSeen, dsFresh]
    let s2 := valOfTrue [1, dsSeen, dsFresh]
    let s3 := valOfTrue [5, dsSeen]
    let s4 := valOfTrue [5, dsSeen, dsFresh]
    let s5 := valOfTrue [2, dsSeen, dsFresh]
    let s6 := valOfTrue [2]
    let s7 := valOfTrue [6]
    let s8 := valOfTrue [3]
    let s9 := valOfTrue [3, dsSeen, dsFresh]
    let s10 := valOfTrue [4, dsSeen, dsFresh]
    -- Stage 1: load(policy), reject write_1
    ratStep deepseekSys ⟨[], s0⟩ (Action.load dsPolicyMod) ⟨[dsPolicyMod], s0⟩ ∧
    isEnabledRAT deepseekSys [dsPolicyMod] (dsWrite 1) s0 = false ∧
    -- Stage 2: read, edit0 (c0 -> c1)
    ratStep deepseekSys ⟨[dsPolicyMod], s0⟩ dsRead ⟨[dsPolicyMod], s1⟩ ∧
    ratStep deepseekSys ⟨[dsPolicyMod], s1⟩ dsEdit0 ⟨[dsPolicyMod], s2⟩ ∧
    -- Stage 3: ext_5 (fresh -> false), reject write_2
    ratStep deepseekSys ⟨[dsPolicyMod], s2⟩ (dsExt 5) ⟨[dsPolicyMod], s3⟩ ∧
    isEnabledRAT deepseekSys [dsPolicyMod] (dsWrite 2) s3 = false ∧
    -- Stage 4: read, write_2 (c2)
    ratStep deepseekSys ⟨[dsPolicyMod], s3⟩ dsRead ⟨[dsPolicyMod], s4⟩ ∧
    ratStep deepseekSys ⟨[dsPolicyMod], s4⟩ (dsWrite 2) ⟨[dsPolicyMod], s5⟩ ∧
    -- Stage 5: unload(policy), ext_6, write_3 succeeds without policy
    ratStep deepseekSys ⟨[dsPolicyMod], s5⟩ (Action.unload dsPolicyMod) ⟨[], s6⟩ ∧
    ratStep deepseekSys ⟨[], s6⟩ (dsExt 6) ⟨[], s7⟩ ∧
    ratStep deepseekSys ⟨[], s7⟩ (dsWrite 3) ⟨[], s8⟩ ∧
    -- Stage 6: reload(policy) resets seen=false, fresh=false -> reject write_4
    ratStep deepseekSys ⟨[], s8⟩ (Action.load dsPolicyMod) ⟨[dsPolicyMod], s8⟩ ∧
    isEnabledRAT deepseekSys [dsPolicyMod] (dsWrite 4) s8 = false ∧
    -- Stage 7: read, write_4 (c4)
    ratStep deepseekSys ⟨[dsPolicyMod], s8⟩ dsRead ⟨[dsPolicyMod], s9⟩ ∧
    ratStep deepseekSys ⟨[dsPolicyMod], s9⟩ (dsWrite 4) ⟨[dsPolicyMod], s10⟩ := by
  refine ⟨ratStepBool_sound _ _ _ _ dsPolicyInit (by decide), by decide,
          ratStepBool_sound _ _ _ _ [] (by decide),
          ratStepBool_sound _ _ _ _ [] (by decide),
          ratStepBool_sound _ _ _ _ [] (by decide), by decide,
          ratStepBool_sound _ _ _ _ [] (by decide),
          ratStepBool_sound _ _ _ _ [] (by decide),
          ratStepBool_sound _ _ _ _ [] (by decide),
          ratStepBool_sound _ _ _ _ [] (by decide),
          ratStepBool_sound _ _ _ _ [] (by decide),
          ratStepBool_sound _ _ _ _ dsPolicyInit (by decide), by decide,
          ratStepBool_sound _ _ _ _ [] (by decide),
          ratStepBool_sound _ _ _ _ [] (by decide)⟩

/-! ### Harness 2: Pi Tool-Disabling, Plan Mode & MCP Search (Section 7.1.2) -/

-- Submodel 2a: Pi Echo Tool Disabling (remains loaded while toggled off/on)
def piEchoMod : ModId := 1
def piEchoEnabled : Fluent := 0
def piEchoRan : Fluent := 1
def piEchoAct : Action := Action.ord 0
def piDisableEcho : Action := Action.ord 1
def piEnableEcho : Action := Action.ord 2

def piEchoSys : RATSystem :=
  { core := { sig := { basicFluents := [], definedFluents := [],
                       actions := [Action.load piEchoMod, Action.unload piEchoMod] }
              staticLaws := [], dynamicLaws := [], nonExecLaws := [] }
    modules := [piEchoMod]
    modOf := fun _ =>
      { id := piEchoMod
        desc := { sig := { basicFluents := [piEchoEnabled, piEchoRan], definedFluents := [],
                           actions := [piEchoAct, piDisableEcho, piEnableEcho] }
                  staticLaws := []
                  dynamicLaws :=
                    [ { head := ⟨piEchoRan, true⟩, ifCond := Formula.top, act := piEchoAct, afterCond := Formula.top },
                      { head := ⟨piEchoEnabled, false⟩, ifCond := Formula.top, act := piDisableEcho, afterCond := Formula.top },
                      { head := ⟨piEchoEnabled, true⟩, ifCond := Formula.top, act := piEnableEcho, afterCond := Formula.top } ]
                  nonExecLaws := [ ⟨piEchoAct, Formula.neg (Formula.atom piEchoEnabled)⟩ ] }
        initFn := fun _ => [[⟨piEchoEnabled, true⟩, ⟨piEchoRan, false⟩]] } }

theorem pi_echo_disable_enable_certified :
    ratStep piEchoSys ⟨[], valOfTrue []⟩ (Action.load piEchoMod) ⟨[piEchoMod], valOfTrue [piEchoEnabled]⟩ ∧
    ratStep piEchoSys ⟨[piEchoMod], valOfTrue [piEchoEnabled]⟩ piEchoAct ⟨[piEchoMod], valOfTrue [piEchoEnabled, piEchoRan]⟩ ∧
    ratStep piEchoSys ⟨[piEchoMod], valOfTrue [piEchoEnabled, piEchoRan]⟩ piDisableEcho ⟨[piEchoMod], valOfTrue [piEchoRan]⟩ ∧
    isEnabledRAT piEchoSys [piEchoMod] piEchoAct (valOfTrue [piEchoRan]) = false ∧
    ratStep piEchoSys ⟨[piEchoMod], valOfTrue [piEchoRan]⟩ piEnableEcho ⟨[piEchoMod], valOfTrue [piEchoEnabled, piEchoRan]⟩ ∧
    isEnabledRAT piEchoSys [piEchoMod] piEchoAct (valOfTrue [piEchoEnabled, piEchoRan]) = true :=
  ⟨ratStepBool_sound _ _ _ _ [⟨piEchoEnabled, true⟩, ⟨piEchoRan, false⟩] (by decide),
   ratStepBool_sound _ _ _ _ [] (by decide),
   ratStepBool_sound _ _ _ _ [] (by decide),
   by decide,
   ratStepBool_sound _ _ _ _ [] (by decide),
   by decide⟩

-- Submodel 2b: Pi Planning Mode (planMode blocks writeDone until leavePlan)
def piPlanMod : ModId := 1
def piWritten : Fluent := 0
def piPlanMode : Fluent := 1
def piWriteAct : Action := Action.ord 0
def piLeavePlan : Action := Action.ord 1

def piPlanSys : RATSystem :=
  { core := { sig := { basicFluents := [piWritten], definedFluents := [],
                       actions := [piWriteAct, Action.load piPlanMod, Action.unload piPlanMod] }
              staticLaws := []
              dynamicLaws := [ { head := ⟨piWritten, true⟩, ifCond := Formula.top, act := piWriteAct, afterCond := Formula.top } ]
              nonExecLaws := [] }
    modules := [piPlanMod]
    modOf := fun _ =>
      { id := piPlanMod
        desc := { sig := { basicFluents := [piPlanMode], definedFluents := [], actions := [piWriteAct, piLeavePlan] }
                  staticLaws := []
                  dynamicLaws := [ { head := ⟨piPlanMode, false⟩, ifCond := Formula.top, act := piLeavePlan, afterCond := Formula.top } ]
                  nonExecLaws := [ ⟨piWriteAct, Formula.atom piPlanMode⟩ ] }
        initFn := fun _ => [[⟨piPlanMode, true⟩]] } }

theorem pi_plan_mode_blocks_until_exit_certified :
    ratStep piPlanSys ⟨[], valOfTrue []⟩ (Action.load piPlanMod) ⟨[piPlanMod], valOfTrue [piPlanMode]⟩ ∧
    isEnabledRAT piPlanSys [piPlanMod] piWriteAct (valOfTrue [piPlanMode]) = false ∧
    ratStep piPlanSys ⟨[piPlanMod], valOfTrue [piPlanMode]⟩ piLeavePlan ⟨[piPlanMod], valOfTrue []⟩ ∧
    ratStep piPlanSys ⟨[piPlanMod], valOfTrue []⟩ piWriteAct ⟨[piPlanMod], valOfTrue [piWritten]⟩ :=
  ⟨ratStepBool_sound _ _ _ _ [⟨piPlanMode, true⟩] (by decide),
   by decide,
   ratStepBool_sound _ _ _ _ [] (by decide),
   ratStepBool_sound _ _ _ _ [] (by decide)⟩

-- Submodel 2c: Pi MCP Search Lifecycle (internal search allowed, direct search gated by `declared`, unload removes all)
def piSearchMod : ModId := 1
def piDeclared : Fluent := 0
def piSearched : Fluent := 1
def piDirectSearch : Action := Action.ord 0
def piInternalSearch1 : Action := Action.ord 1
def piInternalSearch2 : Action := Action.ord 2
def piDeclareTool : Action := Action.ord 3

def piSearchSys : RATSystem :=
  { core := { sig := { basicFluents := [], definedFluents := [],
                       actions := [Action.load piSearchMod, Action.unload piSearchMod] }
              staticLaws := [], dynamicLaws := [], nonExecLaws := [] }
    modules := [piSearchMod]
    modOf := fun _ =>
      { id := piSearchMod
        desc := { sig := { basicFluents := [piDeclared, piSearched], definedFluents := [],
                           actions := [piDirectSearch, piInternalSearch1, piInternalSearch2, piDeclareTool] }
                  staticLaws := []
                  dynamicLaws :=
                    [ { head := ⟨piSearched, true⟩, ifCond := Formula.top, act := piDirectSearch, afterCond := Formula.top },
                      { head := ⟨piSearched, true⟩, ifCond := Formula.top, act := piInternalSearch1, afterCond := Formula.top },
                      { head := ⟨piSearched, true⟩, ifCond := Formula.top, act := piInternalSearch2, afterCond := Formula.top },
                      { head := ⟨piDeclared, true⟩, ifCond := Formula.top, act := piDeclareTool, afterCond := Formula.top } ]
                  nonExecLaws := [ ⟨piDirectSearch, Formula.neg (Formula.atom piDeclared)⟩ ] }
        initFn := fun _ => [[⟨piDeclared, false⟩, ⟨piSearched, false⟩]] } }

theorem pi_mcp_search_lifecycle_certified :
    ratStep piSearchSys ⟨[], valOfTrue []⟩ (Action.load piSearchMod) ⟨[piSearchMod], valOfTrue []⟩ ∧
    isEnabledRAT piSearchSys [piSearchMod] piDirectSearch (valOfTrue []) = false ∧
    isEnabledRAT piSearchSys [piSearchMod] piInternalSearch1 (valOfTrue []) = true ∧
    ratStep piSearchSys ⟨[piSearchMod], valOfTrue []⟩ piDeclareTool ⟨[piSearchMod], valOfTrue [piDeclared]⟩ ∧
    ratStep piSearchSys ⟨[piSearchMod], valOfTrue [piDeclared]⟩ piDirectSearch ⟨[piSearchMod], valOfTrue [piDeclared, piSearched]⟩ ∧
    ratStep piSearchSys ⟨[piSearchMod], valOfTrue [piDeclared, piSearched]⟩ (Action.unload piSearchMod) ⟨[], valOfTrue []⟩ ∧
    isEnabledRAT piSearchSys [] piDirectSearch (valOfTrue []) = false ∧
    isEnabledRAT piSearchSys [] piInternalSearch1 (valOfTrue []) = false :=
  ⟨ratStepBool_sound _ _ _ _ [⟨piDeclared, false⟩, ⟨piSearched, false⟩] (by decide),
   by decide,
   by decide,
   ratStepBool_sound _ _ _ _ [] (by decide),
   ratStepBool_sound _ _ _ _ [] (by decide),
   ratStepBool_sound _ _ _ _ [] (by decide),
   by decide,
   by decide⟩

/-! ### Harness 3: OpenHands Tool Removal with Report Retention (Section 7.1.3) -/

def ohExtraMod : ModId := 1
def ohReportExists : Fluent := 0
def ohReportHasResult : Fluent := 1
def ohResultReturned : Fluent := 2
def ohCreateReport : Action := Action.ord 0
def ohRecordResult : Action := Action.ord 1
def ohExtra21 : Action := Action.ord 2

def openHandsSys : RATSystem :=
  { core :=
      { sig := { basicFluents := [ohReportExists, ohReportHasResult]
                 definedFluents := []
                 actions := [ohCreateReport, ohRecordResult, Action.load ohExtraMod, Action.unload ohExtraMod] }
        staticLaws := []
        dynamicLaws :=
          [ { head := ⟨ohReportExists, true⟩, ifCond := Formula.top, act := ohCreateReport, afterCond := Formula.top },
            { head := ⟨ohReportHasResult, true⟩, ifCond := Formula.top, act := ohRecordResult, afterCond := Formula.atom ohReportExists } ]
        nonExecLaws := [ ⟨ohRecordResult, Formula.neg (Formula.atom ohReportExists)⟩ ] }
    modules := [ohExtraMod]
    modOf := fun _ =>
      { id := ohExtraMod
        desc :=
          { sig := { basicFluents := [ohResultReturned], definedFluents := [], actions := [ohExtra21] }
            staticLaws := []
            dynamicLaws := [ { head := ⟨ohResultReturned, true⟩, ifCond := Formula.top, act := ohExtra21, afterCond := Formula.top } ]
            nonExecLaws := [] }
        initFn := fun _ => [[⟨ohResultReturned, false⟩]] } }

/-- **OpenHands T3 Certification:** Module `extra` satisfies Definition 5 (`IsIndependentExt`),
    so Theorem 1 guarantees exact projection preservation of core report transitions! -/
theorem openhands_extra_is_independent_ext :
    IsIndependentExt openHandsSys [] ohExtraMod := by
  refine ⟨(fun h => by cases h),
          checkWellFormedDesc_sound _ (by decide),
          checkWellFormedDesc_sound _ (by decide),
          ?_, ?_, ?_, ?_⟩
  · intro f hf hmem
    cases hf with
    | head =>
      have hc : containsNat (activeDesc openHandsSys []).sig.allFluents ohResultReturned = false := by decide
      rw [(containsNat_iff _ _).mpr hmem] at hc; exact Bool.noConfusion hc
    | tail _ h1 => cases h1
  · intro a ha hmem
    cases ha with
    | head =>
      have hc : containsAct (activeDesc openHandsSys []).sig.actions ohExtra21 = false := by decide
      rw [(containsAct_iff _ _).mpr hmem] at hc; exact Bool.noConfusion hc
    | tail _ h1 => cases h1
  · intro r hr hact
    cases hr with
    | head => exact Action.noConfusion hact
    | tail _ h1 => cases h1 with
      | head => exact Action.noConfusion hact
      | tail _ h2 => cases h2
  · intro s _
    refine ⟨⟨[⟨ohResultReturned, false⟩], List.Mem.head []⟩, ?_⟩
    intro Y hY
    have hYeq : Y = [⟨ohResultReturned, false⟩] := by
      cases hY with | head => rfl | tail _ hm => cases hm
    rw [hYeq]
    refine ⟨completeLitList_singleton ohResultReturned false, valOfTrue [], ?_⟩
    exact ⟨(fun f hf => by cases hf with | head => rfl | tail _ h1 => cases h1),
           (isCE_iff_IsCE _ _ _).mp (by decide)⟩

/-- **OpenHands Unload & Report Retention Certification (Sec. 7.1.3):**
    Executing `createReport -> load(extra) -> extra21 -> recordResult -> unload(extra)` retains
    `reportExists=true` and `reportHasResult=true` while disabling `extra21`; reloading `extra`
    re-initializes `resultReturned=false` (non-restoration of removed tool state). -/
theorem openhands_unload_retains_report_and_reload_resets_certified :
    let s1 := valOfTrue [ohReportExists]
    let s2 := valOfTrue [ohReportExists, ohResultReturned]
    let s3 := valOfTrue [ohReportExists, ohReportHasResult, ohResultReturned]
    let s4 := valOfTrue [ohReportExists, ohReportHasResult]
    ratStep openHandsSys ⟨[], valOfTrue []⟩ ohCreateReport ⟨[], s1⟩ ∧
    ratStep openHandsSys ⟨[], s1⟩ (Action.load ohExtraMod) ⟨[ohExtraMod], s1⟩ ∧
    ratStep openHandsSys ⟨[ohExtraMod], s1⟩ ohExtra21 ⟨[ohExtraMod], s2⟩ ∧
    ratStep openHandsSys ⟨[ohExtraMod], s2⟩ ohRecordResult ⟨[ohExtraMod], s3⟩ ∧
    ratStep openHandsSys ⟨[ohExtraMod], s3⟩ (Action.unload ohExtraMod) ⟨[], s4⟩ ∧
    isEnabledRAT openHandsSys [] ohExtra21 s4 = false ∧
    ratStep openHandsSys ⟨[], s4⟩ (Action.load ohExtraMod) ⟨[ohExtraMod], s4⟩ ∧
    s4 ohReportExists = true ∧ s4 ohReportHasResult = true ∧ s4 ohResultReturned = false :=
  ⟨ratStepBool_sound _ _ _ _ [] (by decide),
   ratStepBool_sound _ _ _ _ [⟨ohResultReturned, false⟩] (by decide),
   ratStepBool_sound _ _ _ _ [] (by decide),
   ratStepBool_sound _ _ _ _ [] (by decide),
   ratStepBool_sound _ _ _ _ [] (by decide),
   by decide,
   ratStepBool_sound _ _ _ _ [⟨ohResultReturned, false⟩] (by decide),
   rfl, rfl, rfl⟩

/-! ### Harness 4: Connectome Harness2 Dynamic Skill/Guard Composition -/

def h2SkillRO : ModId := 1
def h2AuditIndep : ModId := 2
def h2CacheIndep : ModId := 3
def h2PolicyAdv : ModId := 4

-- Core guard fluents J = {gpuLocked=0, dirtyRepo=1, holdoutSealed=2}
def h2GpuLocked : Fluent := 0
def h2DirtyRepo : Fluent := 1
def h2HoldoutSealed : Fluent := 2
-- Module private fluents
def h2SkillReady : Fluent := 3
def h2CanExec : Fluent := 4       -- defined fluent: canExec ↔ skillReady ∧ ¬gpuLocked
def h2AuditLogged : Fluent := 5
def h2CacheWarm : Fluent := 6
def h2AdvFlag : Fluent := 7

-- Actions
def h2RunCpuCheck : Action := Action.ord 0
def h2CommitLocal : Action := Action.ord 1
def h2RunSkill : Action := Action.ord 10
def h2LogAudit : Action := Action.ord 11
def h2WarmCache : Action := Action.ord 12

def h2CoreDesc : ActionDesc :=
  { sig :=
      { basicFluents := [h2GpuLocked, h2DirtyRepo, h2HoldoutSealed]
        definedFluents := []
        actions := [h2RunCpuCheck, h2CommitLocal,
                    Action.load h2SkillRO, Action.unload h2SkillRO,
                    Action.load h2AuditIndep, Action.unload h2AuditIndep,
                    Action.load h2CacheIndep, Action.unload h2CacheIndep,
                    Action.load h2PolicyAdv, Action.unload h2PolicyAdv] }
    staticLaws := []
    dynamicLaws :=
      [ { head := ⟨h2DirtyRepo, false⟩, ifCond := Formula.top, act := h2RunCpuCheck, afterCond := Formula.top },
        { head := ⟨h2HoldoutSealed, true⟩, ifCond := Formula.top, act := h2CommitLocal, afterCond := Formula.top } ]
    nonExecLaws := [ ⟨h2CommitLocal, Formula.atom h2DirtyRepo⟩ ] }

def h2SkillROMod : TheoryModule :=
  { id := h2SkillRO
    desc :=
      { sig := { basicFluents := [h2GpuLocked, h2SkillReady]
                 definedFluents := [h2CanExec]
                 actions := [h2RunSkill] }
        staticLaws :=
          [ ⟨Head.lit ⟨h2CanExec, true⟩,
              Formula.and (Formula.atom h2SkillReady) (Formula.neg (Formula.atom h2GpuLocked))⟩,
            ⟨Head.lit ⟨h2CanExec, false⟩,
              Formula.or (Formula.neg (Formula.atom h2SkillReady)) (Formula.atom h2GpuLocked)⟩ ]
        dynamicLaws := [ { head := ⟨h2SkillReady, true⟩, ifCond := Formula.top, act := h2RunSkill, afterCond := Formula.top } ]
        nonExecLaws := [ ⟨h2RunSkill, Formula.neg (Formula.atom h2CanExec)⟩ ] }
    initFn := fun _ => [[⟨h2SkillReady, true⟩]] }

def h2AuditIndepMod : TheoryModule :=
  { id := h2AuditIndep
    desc :=
      { sig := { basicFluents := [h2AuditLogged], definedFluents := [], actions := [h2LogAudit] }
        staticLaws := []
        dynamicLaws := [ { head := ⟨h2AuditLogged, true⟩, ifCond := Formula.top, act := h2LogAudit, afterCond := Formula.top } ]
        nonExecLaws := [] }
    initFn := fun _ => [[⟨h2AuditLogged, false⟩]] }

def h2CacheIndepMod : TheoryModule :=
  { id := h2CacheIndep
    desc :=
      { sig := { basicFluents := [h2CacheWarm], definedFluents := [], actions := [h2WarmCache] }
        staticLaws := []
        dynamicLaws := [ { head := ⟨h2CacheWarm, true⟩, ifCond := Formula.top, act := h2WarmCache, afterCond := Formula.top } ]
        nonExecLaws := [] }
    initFn := fun _ => [[⟨h2CacheWarm, false⟩]] }

def h2PolicyAdvMod : TheoryModule :=
  { id := h2PolicyAdv
    desc :=
      { sig := { basicFluents := [h2GpuLocked, h2AdvFlag], definedFluents := [], actions := [h2CommitLocal] }
        staticLaws := []
        dynamicLaws := []
        -- Adversarial policy blocks core `commitLocal` when `gpuLocked`! Violates Cond. (iii) & Def. 5!
        nonExecLaws := [ ⟨h2CommitLocal, Formula.atom h2GpuLocked⟩ ] }
    initFn := fun _ => [[⟨h2AdvFlag, true⟩]] }

def harness2Sys : RATSystem :=
  { core := h2CoreDesc
    modules := [h2SkillRO, h2AuditIndep, h2CacheIndep, h2PolicyAdv]
    modOf := fun id =>
      if id = h2SkillRO then h2SkillROMod
      else if id = h2AuditIndep then h2AuditIndepMod
      else if id = h2CacheIndep then h2CacheIndepMod
      else h2PolicyAdvMod }

/-- **Harness2 T4 Certification:** `skill_ro` satisfies Section 5.4 `IsReadOnlyExt` over core `[]`
    with stratified order `qOrd = [h2CanExec]`, so Theorem 2 preserves all core Harness2 transitions. -/
theorem harness2_skill_ro_is_readonly_ext :
    IsReadOnlyExt harness2Sys [] h2SkillRO [h2CanExec] := by
  refine ⟨(fun h => by cases h),
          checkWellFormedDesc_sound _ (by decide),
          checkWellFormedDesc_sound _ (by decide),
          by decide,
          checkNoDupFluents_sound _ (by decide),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; exact Iff.rfl
  · intro r hr
    cases hr with
    | head => exact ⟨⟨h2CanExec, true⟩, rfl, List.Mem.head []⟩
    | tail _ h1 => cases h1 with
      | head => exact ⟨⟨h2CanExec, false⟩, rfl, List.Mem.head []⟩
      | tail _ h2 => cases h2
  · intro i hi r hr l hh _ f hf
    cases hr with
    | head =>
      cases hf with
      | head => exact Or.inr (Or.inl (List.Mem.head []))
      | tail _ h1 => cases h1 with
        | head => exact Or.inl (List.Mem.head _)
        | tail _ h2 => cases h2
    | tail _ h1 => cases h1 with
      | head =>
        cases hf with
        | head => exact Or.inr (Or.inl (List.Mem.head []))
        | tail _ h2 => cases h2 with
          | head => exact Or.inl (List.Mem.head _)
          | tail _ h3 => cases h3
      | tail _ h2 => cases h2
  · intro i hi X
    have hi0 : i = 0 := by cases i with | zero => rfl | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hi))
    subst hi0
    show reductHasLit (staticRules h2SkillROMod.desc) X ⟨h2CanExec, true⟩ ≠
         reductHasLit (staticRules h2SkillROMod.desc) X ⟨h2CanExec, false⟩
    dsimp only [reductHasLit, staticRules, h2SkillROMod, List.map, List.any, Formula.eval]
    cases X h2SkillReady <;> cases X h2GpuLocked <;> exact Bool.noConfusion
  · intro r hr
    cases hr with
    | head => exact List.Mem.head []
    | tail _ h1 => cases h1
  · intro r hr _ _
    cases hr with
    | head => rfl
    | tail _ h1 => cases h1
  · intro a _ _ u p _ ⟨_, hf⟩
    have hm : harness2Sys.modOf h2SkillRO = h2SkillROMod := rfl
    rw [hm] at hf
    dsimp only [reductHasLit, ordDynamicRules, h2SkillROMod, List.filter, List.map, List.any, Formula.eval] at hf
    cases hda : decide (h2RunSkill = a) with
    | true =>
      rw [hda] at hf; dsimp only [Bool.and, List.map, List.any, Formula.eval] at hf
      have hne : decide (Head.lit { fluent := h2SkillReady, pos := true } = Head.lit { fluent := p, pos := false }) = false := by
        apply bool_eq_false_of_not_true
        intro heq
        exact Bool.noConfusion (Lit.mk.inj (Head.lit.inj (of_decide_eq_true heq))).2
      rw [hne] at hf
      exact Bool.noConfusion hf
    | false =>
      rw [hda] at hf; dsimp only [Bool.and, List.map, List.any] at hf
      exact Bool.noConfusion hf
  · intro r hr aid hact hmem
    cases hr with
    | head =>
      have haid : aid = 10 := (Action.ord.inj hact).symm
      rw [haid] at hmem
      have hc : containsAct (activeDesc harness2Sys []).sig.actions (Action.ord 10) = false := by decide
      rw [(containsAct_iff _ _).mpr hmem] at hc
      exact Bool.noConfusion hc
    | tail _ h1 => cases h1
  · intro s _
    refine ⟨⟨[⟨h2SkillReady, true⟩], List.Mem.head []⟩, ?_⟩
    intro Y hY
    have hYeq : Y = [⟨h2SkillReady, true⟩] := by
      cases hY with | head => rfl | tail _ hm => cases hm
    rw [hYeq]
    exact completeLitList_singleton h2SkillReady true

/-- **Harness2 T5 Certification:** `audit_indep` and `cache_indep` satisfy `JointlyIndependent`,
    so Theorem 3 guarantees `Post_{audit;cache}(C) = Post_{cache;audit}(C) ≠ ∅`. -/
theorem harness2_audit_cache_jointly_independent :
    JointlyIndependent harness2Sys [] h2AuditIndep h2CacheIndep := by
  have hIndepAudit : IsIndependentExt harness2Sys [] h2AuditIndep := by
    refine ⟨(fun h => by cases h), checkWellFormedDesc_sound _ (by decide),
            checkWellFormedDesc_sound _ (by decide), ?_, ?_, ?_, ?_⟩
    · intro f hf hmem
      cases hf with
      | head =>
        have hc : containsNat (activeDesc harness2Sys []).sig.allFluents h2AuditLogged = false := by decide
        rw [(containsNat_iff _ _).mpr hmem] at hc; exact Bool.noConfusion hc
      | tail _ h1 => cases h1
    · intro a ha hmem
      cases ha with
      | head =>
        have hc : containsAct (activeDesc harness2Sys []).sig.actions h2LogAudit = false := by decide
        rw [(containsAct_iff _ _).mpr hmem] at hc; exact Bool.noConfusion hc
      | tail _ h1 => cases h1
    · intro r hr hact
      cases hr with
      | head => exact Action.noConfusion hact
      | tail _ h1 => cases h1 with
        | head => exact Action.noConfusion hact
        | tail _ h2 => cases h2
    · intro s _
      refine ⟨⟨[⟨h2AuditLogged, false⟩], List.Mem.head []⟩, ?_⟩
      intro Y hY
      have hYeq : Y = [⟨h2AuditLogged, false⟩] := by cases hY with | head => rfl | tail _ hm => cases hm
      rw [hYeq]
      exact ⟨completeLitList_singleton h2AuditLogged false, valOfTrue [],
             ⟨(fun f hf => by cases hf with | head => rfl | tail _ h1 => cases h1),
              (isCE_iff_IsCE _ _ _).mp (by decide)⟩⟩
  have hIndepCache : IsIndependentExt harness2Sys [] h2CacheIndep := by
    refine ⟨(fun h => by cases h), checkWellFormedDesc_sound _ (by decide),
            checkWellFormedDesc_sound _ (by decide), ?_, ?_, ?_, ?_⟩
    · intro f hf hmem
      cases hf with
      | head =>
        have hc : containsNat (activeDesc harness2Sys []).sig.allFluents h2CacheWarm = false := by decide
        rw [(containsNat_iff _ _).mpr hmem] at hc; exact Bool.noConfusion hc
      | tail _ h1 => cases h1
    · intro a ha hmem
      cases ha with
      | head =>
        have hc : containsAct (activeDesc harness2Sys []).sig.actions h2WarmCache = false := by decide
        rw [(containsAct_iff _ _).mpr hmem] at hc; exact Bool.noConfusion hc
      | tail _ h1 => cases h1
    · intro r hr hact
      cases hr with
      | head => exact Action.noConfusion hact
      | tail _ h1 => cases h1 with
        | head => exact Action.noConfusion hact
        | tail _ h2 => cases h2
    · intro s _
      refine ⟨⟨[⟨h2CacheWarm, false⟩], List.Mem.head []⟩, ?_⟩
      intro Y hY
      have hYeq : Y = [⟨h2CacheWarm, false⟩] := by cases hY with | head => rfl | tail _ hm => cases hm
      rw [hYeq]
      exact ⟨completeLitList_singleton h2CacheWarm false, valOfTrue [],
             ⟨(fun f hf => by cases hf with | head => rfl | tail _ h1 => cases h1),
              (isCE_iff_IsCE _ _ _).mp (by decide)⟩⟩
  refine ⟨by decide, hIndepAudit, hIndepCache, ?_, ?_⟩
  · intro f hf1 hf2
    cases hf1 with
    | head => cases hf2 with | tail _ h1 => cases h1
    | tail _ h1 => cases h1
  · intro a ha1 ha2
    cases ha1 with
    | head => cases ha2 with | tail _ h1 => cases h1
    | tail _ h1 => cases h1

/-- **Harness2 Fail-Closed Extension Gate Certification:**
    `checkRatExtension` classifies `skill_ro` as `readOnly`, `audit_indep` and `cache_indep`
    as `independent`, verifies `(audit_indep, cache_indep)` commute via `checkJointCommutativity`,
    and rejects `policy_adv` (blocking `commitLocal` on `gpuLocked`) as `rejected`! -/
theorem harness2_extension_checker_certified :
    let s0 := valOfTrue [h2HoldoutSealed]
    checkWellFormedDesc dsPolicyDesc = true ∧
    checkWellFormedDesc (piPlanSys.modOf piPlanMod).desc = true ∧
    checkWellFormedDesc h2PolicyAdvMod.desc = true ∧
    checkRatExtension harness2Sys [] h2SkillRO [h2CanExec] s0 = ExtensionVerdict.readOnly ∧
    checkRatExtension harness2Sys [] h2AuditIndep [] s0 = ExtensionVerdict.independent ∧
    checkRatExtension harness2Sys [] h2CacheIndep [] s0 = ExtensionVerdict.independent ∧
    checkRatExtension harness2Sys [] h2PolicyAdv [] s0 = ExtensionVerdict.rejected ∧
    checkJointCommutativity harness2Sys [] h2AuditIndep h2CacheIndep s0 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Concrete Non-Vacuity Inhabitants (`ValidRATSystem`, `IsAcyclicStaticOrder`, `IsAcyclicStepOrder`) -/

private theorem wellFormedDesc_union_noDef (d1 d2 : ActionDesc)
    (hWF1 : WellFormedDesc d1) (hWF2 : WellFormedDesc d2)
    (hDef1 : d1.sig.definedFluents = []) (hDef2 : d2.sig.definedFluents = []) :
    WellFormedDesc (unionDesc d1 d2) ∧ (unionDesc d1 d2).sig.definedFluents = [] := by
  have hDefU : (unionDesc d1 d2).sig.definedFluents = [] := by
    unfold unionDesc unionSig; dsimp only; rw [hDef1, hDef2]; rfl
  refine ⟨⟨fun f _ hfd => (by rw [hDefU] at hfd; cases hfd), ?_, ?_, ?_⟩, hDefU⟩
  · intro r hr
    cases (mem_append_iff d1.staticLaws d2.staticLaws r).mp hr with
    | inl hr1 =>
      exact ⟨fun l hl => (union_allFluents_sameElems d1.sig d2.sig l.fluent).mpr
               ((mem_append_iff _ _ _).mpr (Or.inl ((hWF1.2.1 r hr1).1 l hl))),
             fun f hf => (union_allFluents_sameElems d1.sig d2.sig f).mpr
               ((mem_append_iff _ _ _).mpr (Or.inl ((hWF1.2.1 r hr1).2 f hf)))⟩
    | inr hr2 =>
      exact ⟨fun l hl => (union_allFluents_sameElems d1.sig d2.sig l.fluent).mpr
               ((mem_append_iff _ _ _).mpr (Or.inr ((hWF2.2.1 r hr2).1 l hl))),
             fun f hf => (union_allFluents_sameElems d1.sig d2.sig f).mpr
               ((mem_append_iff _ _ _).mpr (Or.inr ((hWF2.2.1 r hr2).2 f hf)))⟩
  · intro r hr
    cases (mem_append_iff d1.dynamicLaws d2.dynamicLaws r).mp hr with
    | inl hr1 =>
      exact ⟨(mem_append_iff _ _ _).mpr (Or.inl (hWF1.2.2.1 r hr1).1),
             (mem_append_iff _ _ _).mpr (Or.inl (hWF1.2.2.1 r hr1).2.1),
             fun f hf => (union_allFluents_sameElems d1.sig d2.sig f).mpr
               ((mem_append_iff _ _ _).mpr (Or.inl ((hWF1.2.2.1 r hr1).2.2.1 f hf))),
             fun f hf => (union_allFluents_sameElems d1.sig d2.sig f).mpr
               ((mem_append_iff _ _ _).mpr (Or.inl ((hWF1.2.2.1 r hr1).2.2.2 f hf)))⟩
    | inr hr2 =>
      exact ⟨(mem_append_iff _ _ _).mpr (Or.inr (hWF2.2.2.1 r hr2).1),
             (mem_append_iff _ _ _).mpr (Or.inr (hWF2.2.2.1 r hr2).2.1),
             fun f hf => (union_allFluents_sameElems d1.sig d2.sig f).mpr
               ((mem_append_iff _ _ _).mpr (Or.inr ((hWF2.2.2.1 r hr2).2.2.1 f hf))),
             fun f hf => (union_allFluents_sameElems d1.sig d2.sig f).mpr
               ((mem_append_iff _ _ _).mpr (Or.inr ((hWF2.2.2.1 r hr2).2.2.2 f hf)))⟩
  · intro r hr
    cases (mem_append_iff d1.nonExecLaws d2.nonExecLaws r).mp hr with
    | inl hr1 =>
      exact ⟨(mem_append_iff _ _ _).mpr (Or.inl (hWF1.2.2.2 r hr1).1),
             fun f hf => (union_allFluents_sameElems d1.sig d2.sig f).mpr
               ((mem_append_iff _ _ _).mpr (Or.inl ((hWF1.2.2.2 r hr1).2 f hf)))⟩
    | inr hr2 =>
      exact ⟨(mem_append_iff _ _ _).mpr (Or.inr (hWF2.2.2.2 r hr2).1),
             fun f hf => (union_allFluents_sameElems d1.sig d2.sig f).mpr
               ((mem_append_iff _ _ _).mpr (Or.inr ((hWF2.2.2.2 r hr2).2 f hf)))⟩

/-- **Non-Vacuity Witness (T6 `ValidRATSystem`):** Concrete inhabitant certifying that
    `openHandsSys` satisfies every obligation of `ValidRATSystem`. -/
theorem openhands_is_valid_rat_system : ValidRATSystem openHandsSys := by
  have hWFCore : WellFormedDesc openHandsSys.core := checkWellFormedDesc_sound _ (by decide)
  have hWFMod0 : WellFormedDesc (openHandsSys.modOf ohExtraMod).desc :=
    checkWellFormedDesc_sound _ (by decide)
  have hWFMod : ∀ m, WellFormedDesc (openHandsSys.modOf m).desc := fun _ => hWFMod0
  have hFold : ∀ (K : List ModId) (acc : ActionDesc),
      WellFormedDesc acc → acc.sig.definedFluents = [] →
      WellFormedDesc (K.foldl (fun a m => unionDesc a (openHandsSys.modOf m).desc) acc) := by
    intro K
    induction K with
    | nil => intro acc hWF _; exact hWF
    | cons hd tl ih =>
      intro acc hWF hDef
      have ⟨hWF', hDef'⟩ := wellFormedDesc_union_noDef acc (openHandsSys.modOf hd).desc hWF (hWFMod hd) hDef rfl
      exact ih (unionDesc acc (openHandsSys.modOf hd).desc) hWF' hDef'
  refine ⟨checkNoDupFluents_sound _ (by decide), hWFCore, fun m _ => hWFMod m,
          fun K _ => hFold K openHandsSys.core hWFCore rfl, ?_⟩
  intro _ _ _ _ _
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro _ Y hY l hl
  have hYeq : Y = [⟨ohResultReturned, false⟩] := by
    cases hY with | head => rfl | tail _ hm => cases hm
  rw [hYeq] at hl
  cases hl with
  | head => exact List.Mem.head []
  | tail _ hm => cases hm

/-- **Non-Vacuity Witness (T2 `IsAcyclicStaticOrder`):** Concrete non-trivial inhabitant
    certifying `h2SkillROMod.desc` admits acyclic defined-fluent order `[h2CanExec]`. -/
theorem h2_skill_ro_is_acyclic_static_order :
    IsAcyclicStaticOrder h2SkillROMod.desc [h2CanExec] := by
  refine ⟨fun _ => Iff.rfl, ?_, ?_⟩
  · intro f hfb hfd
    cases hfd with
    | head =>
      cases hfb with
      | tail _ h1 => cases h1 with
        | tail _ h2 => cases h2
    | tail _ h1 => cases h1
  · intro _ _ r hr _ _ _ f hf
    cases hr with
    | head =>
      cases hf with
      | head => exact Or.inl (List.Mem.tail _ (List.Mem.head []))
      | tail _ h1 => cases h1 with
        | head => exact Or.inl (List.Mem.head _)
        | tail _ h2 => cases h2
    | tail _ h1 => cases h1 with
      | head =>
        cases hf with
        | head => exact Or.inl (List.Mem.tail _ (List.Mem.head []))
        | tail _ h2 => cases h2 with
          | head => exact Or.inl (List.Mem.head _)
          | tail _ h3 => cases h3
      | tail _ h2 => cases h2

/-- **Non-Vacuity Witness (T2 `IsAcyclicStepOrder`):** Concrete non-trivial inhabitant
    certifying the live Harness2 `load(skill_ro)` single-step causal rules admit acyclic
    total fluent ordering `[0, 1, 2, 3, 4]`. -/
theorem h2_load_skill_is_acyclic_step_order :
    IsAcyclicStepOrder
      (staticRules (activeDesc harness2Sys [h2SkillRO]) ++
        dynamicRulesRAT (activeDesc harness2Sys []) (activeDesc harness2Sys [h2SkillRO])
          (valOfTrue []) (Action.load h2SkillRO))
      (activeDesc harness2Sys [h2SkillRO]).sig.allFluents
      [h2GpuLocked, h2DirtyRepo, h2HoldoutSealed, h2SkillReady, h2CanExec] := by
  refine ⟨checkNoDupFluents_sound _ (by decide), ?_, ?_, ?_⟩
  · intro x
    show x ∈ [0, 1, 2, 3, 4] ↔ x ∈ [0, 1, 2, 0, 3, 4]
    constructor
    · intro h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h1 => cases h1 with
        | head => exact List.Mem.tail _ (List.Mem.head _)
        | tail _ h2 => cases h2 with
          | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          | tail _ h3 => cases h3 with
            | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
            | tail _ h4 => cases h4 with
              | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
              | tail _ h5 => cases h5
    · intro h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h1 => cases h1 with
        | head => exact List.Mem.tail _ (List.Mem.head _)
        | tail _ h2 => cases h2 with
          | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          | tail _ h3 => cases h3 with
            | head => exact List.Mem.head _
            | tail _ h4 => cases h4 with
              | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              | tail _ h5 => cases h5 with
                | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
                | tail _ h6 => cases h6
  · intro r hr f hf
    change r ∈ staticRules h2SkillROMod.desc at hr
    cases hr with
    | head =>
      cases hf with
      | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      | tail _ h1 => cases h1 with
        | head => exact List.Mem.head _
        | tail _ h2 => cases h2
    | tail _ h1 => cases h1 with
      | head =>
        cases hf with
        | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        | tail _ h2 => cases h2 with
          | head => exact List.Mem.head _
          | tail _ h3 => cases h3
      | tail _ h2 => cases h2
  · intro i hi r hr l hh hlf f hf
    change r ∈ staticRules h2SkillROMod.desc at hr
    have h4 : l.fluent = 4 := by
      cases hr with
      | head => exact congrArg Lit.fluent (Head.lit.inj hh).symm
      | tail _ h1 => cases h1 with
        | head => exact congrArg Lit.fluent (Head.lit.inj hh).symm
        | tail _ h2 => cases h2
    have hord4 : ([0, 1, 2, 3, 4] : List Fluent)[i] = 4 := hlf.symm.trans h4
    have hi4 : i = 4 := by
      cases i with
      | zero => have h0 : (0 : Nat) = 4 := hord4; cases h0
      | succ i1 => cases i1 with
        | zero => have h1 : (1 : Nat) = 4 := hord4; cases h1
        | succ i2 => cases i2 with
          | zero => have h2 : (2 : Nat) = 4 := hord4; cases h2
          | succ i3 => cases i3 with
            | zero => have h3 : (3 : Nat) = 4 := hord4; cases h3
            | succ i4 => cases i4 with
              | zero => rfl
              | succ k =>
                exact False.elim (Nat.not_lt_zero k
                  (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                      (Nat.lt_of_succ_lt_succ hi))))))
    subst hi4
    show f ∈ ([0, 1, 2, 3] : List Fluent)
    cases hr with
    | head =>
      cases hf with
      | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      | tail _ h1 => cases h1 with
        | head => exact List.Mem.head _
        | tail _ h2 => cases h2
    | tail _ h1 => cases h1 with
      | head =>
        cases hf with
        | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        | tail _ h2 => cases h2 with
          | head => exact List.Mem.head _
          | tail _ h3 => cases h3
      | tail _ h2 => cases h2

/-- Negative witness system for A3: private (`50 <-> 51`) and shared-interface (`0` + `50 <-> 51`)
    cyclic modules MUST be classified `ExtensionVerdict.rejected` by `checkRatExtension`. -/
def h2PrivateCyclicMod : TheoryModule :=
  { id := 5
    desc :=
      { sig := { basicFluents := [], definedFluents := [50, 51], actions := [] }
        staticLaws :=
          [ ⟨Head.lit ⟨50, true⟩, Formula.atom 51⟩
          , ⟨Head.lit ⟨50, false⟩, Formula.neg (Formula.atom 51)⟩
          , ⟨Head.lit ⟨51, true⟩, Formula.atom 50⟩
          , ⟨Head.lit ⟨51, false⟩, Formula.neg (Formula.atom 50)⟩ ]
        dynamicLaws := []
        nonExecLaws := [] }
    initFn := fun _ => [[]] }

def h2SharedCyclicMod : TheoryModule :=
  { id := 6
    desc :=
      { sig := { basicFluents := [h2GpuLocked], definedFluents := [50, 51], actions := [] }
        staticLaws :=
          [ ⟨Head.lit ⟨50, true⟩, Formula.and (Formula.atom 51) (Formula.neg (Formula.atom h2GpuLocked))⟩
          , ⟨Head.lit ⟨50, false⟩, Formula.or (Formula.neg (Formula.atom 51)) (Formula.atom h2GpuLocked)⟩
          , ⟨Head.lit ⟨51, true⟩, Formula.atom 50⟩
          , ⟨Head.lit ⟨51, false⟩, Formula.neg (Formula.atom 50)⟩ ]
        dynamicLaws := []
        nonExecLaws := [] }
    initFn := fun _ => [[]] }

def h2CyclicProbeSys : RATSystem :=
  { core := h2CoreDesc
    modules := [5, 6]
    modOf := fun id => if id = 5 then h2PrivateCyclicMod else h2SharedCyclicMod }

theorem cyclic_extensions_rejected_certified :
    let s0 := valOfTrue [h2HoldoutSealed]
    checkRatExtension h2CyclicProbeSys [] 5 [50, 51] s0 = ExtensionVerdict.rejected ∧
    checkRatExtension h2CyclicProbeSys [] 5 [51, 50] s0 = ExtensionVerdict.rejected ∧
    checkRatExtension h2CyclicProbeSys [] 6 [50, 51] s0 = ExtensionVerdict.rejected ∧
    checkRatExtension h2CyclicProbeSys [] 6 [51, 50] s0 = ExtensionVerdict.rejected :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ### Compositional Capstones & ConstellationCore WireJson Reuse -/

/-- **WireJson LF Safety Capstone:** Directly instantiates Tier-1 `WireJsonLfSafeSpec`
    from vendored `ConstellationCore.WireJson.escapeJsonChars_noRawCrLf` (`0` axioms `[]`). -/
theorem actioncert_wire_json_lf_hygiene : WireJsonLfSafeSpec :=
  fun cs => escapeJsonChars_noRawCrLf cs

/-- **ActionCert Frontier Unified Capstone (`T1–T6` + All Sharpness Counterexamples + 4 Harnesses):**
    Packages all six RAT theorems' sharpness boundaries and all four executable harness certifications
    into a single zero-sorry kernel witness. -/
theorem actioncert_frontier_complete_pack :
    -- T1–T6 Sharpness Witnesses
    (nextModules [] (Action.load 0) ≠ []) ∧
    (inClosureDesc cyclicStaticDesc (fun _ => false) (fun _ => false) ∧
     inClosureDesc cyclicStaticDesc (fun _ => false) (fun _ => true) ∧
     ¬ AgreeOn cyclicStaticDesc.sig.allFluents (fun _ => false) (fun _ => true)) ∧
    (isEnabledRAT sec53PolicySystem [] (Action.load 0) (fun _ => true) = true ∧
     InSucc0 sec53PolicySystem [] (fun _ => true) (fun _ => true) ∧
     ∀ w : Valuation, ¬ ratStep sec53PolicySystem ⟨[], fun _ => true⟩ (Action.load 0) ⟨[0], w⟩) ∧
    (ratStep t4Cond3BlockingSystem ⟨[], fun _ => false⟩ (Action.ord 0) ⟨[], fun _ => true⟩ ∧
     ∀ w : Valuation, ¬ ratStep t4Cond3BlockingSystem
       ⟨[0], fun f => decide (f = 1) || decide (f = 2)⟩ (Action.ord 0) ⟨[0], w⟩) ∧
    ((∃ s1, ratStep t5WitnessASystem ⟨[], fun _ => false⟩ (Action.load 0) ⟨[0], s1⟩ ∧
            ratStep t5WitnessASystem ⟨[0], s1⟩ (Action.load 1) ⟨[0, 1], fun f => decide (f = 0)⟩) ∧
     (∀ s2, ¬ (ratStep t5WitnessASystem ⟨[], fun _ => false⟩ (Action.load 1) ⟨[1], s2⟩ ∧
               ratStep t5WitnessASystem ⟨[1], s2⟩ (Action.load 0) ⟨[1, 0], fun f => decide (f = 0)⟩))) ∧
    (ratStep t5WitnessBSystem ⟨[0], fun _ => true⟩ (Action.unload 0) ⟨[], fun _ => false⟩ ∧
     ratStep t5WitnessBSystem ⟨[], fun _ => false⟩ (Action.load 0) ⟨[0], fun _ => false⟩ ∧
     ∀ s1 s2,
       ratStep t5WitnessBSystem ⟨[0], fun _ => true⟩ (Action.unload 0) ⟨[], s1⟩ →
       ratStep t5WitnessBSystem ⟨[], s1⟩ (Action.load 0) ⟨[0], s2⟩ →
       s2 0 = false ∧ s2 0 ≠ (fun _ => true) 0) ∧
    (IsCE [1] (buggyNoVisInertiaTheory true) (fun _ => true) ∧
     ¬ IsCE [1] [⟨Head.lit ⟨1, false⟩, Formula.top⟩] (fun _ => true) ∧
     IsCE [1] [⟨Head.lit ⟨1, false⟩, Formula.top⟩] (fun _ => false)) ∧
    -- 4 Executable Harness Certifications + WireJson Hygiene
    IsIndependentExt openHandsSys [] ohExtraMod ∧
    IsReadOnlyExt harness2Sys [] h2SkillRO [h2CanExec] ∧
    JointlyIndependent harness2Sys [] h2AuditIndep h2CacheIndep ∧
    WireJsonLfSafeSpec :=
  ⟨t1_reconf_breaks_fixed_K_witness,
   t2_cyclic_static_two_closures_witness,
   t3_sec53_shared_policy_counterexample,
   t4_cond3_blocking_violation_counterexample,
   t5_witnessA_missing_hyp4_noncommutativity,
   t5_witnessB_unload_reload_non_restoration,
   t6_dropped_vis_phantom_inertia_counterexample,
   openhands_extra_is_independent_ext,
   harness2_skill_ro_is_readonly_ext,
   harness2_audit_cache_jointly_independent,
   actioncert_wire_json_lf_hygiene⟩

end ActionCert.HarnessModels
