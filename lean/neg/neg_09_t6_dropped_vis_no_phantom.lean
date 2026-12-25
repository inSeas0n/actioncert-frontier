/-
  neg_09_t6_dropped_vis_no_phantom.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: guarded visibility translation allows phantom `reg1 = true` on fresh module load.
-/
import ActionCert
open ActionCert.Syntax

example : isCE [1] [⟨Head.lit ⟨1, false⟩, Formula.top⟩] (fun _ => true) = true := by
  decide
