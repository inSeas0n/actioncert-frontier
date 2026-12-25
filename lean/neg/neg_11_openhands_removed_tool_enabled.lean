/-
  neg_11_openhands_removed_tool_enabled.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: OpenHands tool `extra21` remains enabled after `unload(extra)`.
-/
import ActionCert
open ActionCert.Semantics
open ActionCert.HarnessModels

example : isEnabledRAT openHandsSys [] ohExtra21 (valOfTrue [ohReportExists, ohReportHasResult]) = true := by
  decide
