# Security Policy

## Scope & Defensive-Only Verification Posture

`ActionCert` is a defensive-only formal verification and cross-language parity repository certifying Reconfigurable Action Theories (RAT, `arXiv:2611.12300`) and dynamic agent-harness composition invariants in Pure-`Init` Lean `4.37.0` paired with a stdlib-only Python reference evaluator.

- **Zero unpatched live defects disclosed:** All harness case studies (DeepSeek observation-policy plugin, Pi dynamic tool disabling / planning mode / MCP search, OpenHands tool removal with report retention, and Connectome Harness2 `gpu_locked + skill_load + permit_guard`) are abstract finite-state formal models verified locally in memory (`0` network calls, `0` exploit or DoS payloads, `0 B` GPU).
- **Fail-closed safety checker:** The polynomial-time `check_rat_extension` pre-load verifier rejects non-independent, blocking, syntactically unstratified/cyclic (both private and shared-interface), and incompletely initialized module extensions by default, while `check_joint_commutativity` rejects non-commuting pairs.

## Reporting a Security or Soundness Issue

For soundness bugs, TCB scanner gaps, or reproducibility defects in `ActionCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
