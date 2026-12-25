/-
  neg_08_t5_unload_reload_restores.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: Witness B `unload(0); load(0)` restores private fluent `connected = true`.
-/
import ActionCert
open ActionCert.Semantics
open ActionCert.Commutativity
open ActionCert.HarnessModels

example : ratStepBool t5WitnessBSystem ⟨[], fun _ => false⟩ (Action.load 0)
    ⟨[0], fun _ => true⟩ [⟨0, false⟩] = true := by
  decide
