/-
  neg_04_t2_cyclic_unique_closure.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: cyclic static theory (`a <-> b`) admits at most one causal closure.
-/
import ActionCert
open ActionCert.Spec
open ActionCert.Syntax
open ActionCert.Semantics
open ActionCert.FixedAndUnique

example : isCE cyclicStaticDesc.sig.allFluents (stateTheoryDesc cyclicStaticDesc (fun _ => true)) (fun _ => true) = false := by
  decide
