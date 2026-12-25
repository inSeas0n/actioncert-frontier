/-
  neg_12_harness2_adversarial_skill_passes.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: Connectome Harness2 `checkRatExtension` accepts adversarial policy `policy_adv` as read-only.
-/
import ActionCert
open ActionCert.HarnessModels

example : checkRatExtension harness2Sys [] h2PolicyAdv [] (valOfTrue [h2HoldoutSealed]) = ExtensionVerdict.readOnly := by
  decide
