/-
  neg_03_t1_reconf_preserves_k.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: reconfiguring action `load 0` leaves active set `[]` unchanged.
-/
import ActionCert
open ActionCert.Semantics

example : nextModules [] (Action.load 0) = [] := by
  decide
