/-
  neg_10_deepseek_unobserved_write_allowed.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: DeepSeek observation-policy plugin permits unobserved `write_1` immediately after `load(policy)`.
-/
import ActionCert
open ActionCert.Semantics
open ActionCert.HarnessModels

example : isEnabledRAT deepseekSys [dsPolicyMod] (dsWrite 1) (valOfTrue [0]) = true := by
  decide
