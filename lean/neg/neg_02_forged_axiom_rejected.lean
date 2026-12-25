/-
  neg_02_forged_axiom_rejected.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  A forged `axiom` leaks into `#print axioms` and fails the `#guard_msgs` axiom-ceiling gate.
-/
import ActionCert

axiom forged_rat_axiom : False

theorem forged_from_axiom : False := forged_rat_axiom

/-- info: 'forged_from_axiom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms forged_from_axiom
