/-
  neg_07_t5_missing_hyp4_commutes.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: Witness A (missing Hypothesis iv) reaches `{x=true, y=false}` under `load(1); load(0)`.
-/
import ActionCert
open ActionCert.Semantics
open ActionCert.Commutativity
open ActionCert.HarnessModels

example : ratStepBool t5WitnessASystem ⟨[1], fun _ => false⟩ (Action.load 0)
    ⟨[1, 0], fun f => decide (f = 0)⟩ [⟨0, false⟩] = true := by
  decide
