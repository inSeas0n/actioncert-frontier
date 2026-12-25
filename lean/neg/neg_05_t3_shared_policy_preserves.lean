/-
  neg_05_t3_shared_policy_preserves.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: Sec. 5.3 shared policy module `P` admits a successor upon `load(0)` from `{taskDone}`.
-/
import ActionCert
open ActionCert.Semantics
open ActionCert.Preservation
open ActionCert.HarnessModels

example : ratStepBool sec53PolicySystem ⟨[], fun _ => true⟩ (Action.load 0) ⟨[0], fun _ => true⟩ [] = true := by
  decide
