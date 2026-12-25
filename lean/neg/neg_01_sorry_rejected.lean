/-
  neg_01_sorry_rejected.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  Under `-DwarningAsError=true -Dwarn.sorry=true`, any `sorry` fails kernel compilation.
-/
import ActionCert

theorem forged_sorry_claim : False := by
  sorry
