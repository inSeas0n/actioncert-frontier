/-
  neg_06_t4_blocking_readonly_preserves.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: Condition (iii)-violating module still allows core `finishTask` when `reg = true`.
-/
import ActionCert
open ActionCert.Semantics
open ActionCert.Preservation

example : isEnabledRAT t4Cond3BlockingSystem [0] (Action.ord 0) (fun f => decide (f = 1) || decide (f = 2)) = true := by
  decide
