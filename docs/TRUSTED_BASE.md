# ActionCert Anti-Goodhart Dual-TCB & Modeling Boundary Audit

**Repository:** `actioncert-frontier` (`v1.0.0`, `2026-12-25`) · **Lean Toolchain:** `leanprover/lean4:v4.37.0` (Pure-`Init`, `0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly `<= {propext}`) · **Hardware:** `0 B` GPU.

---

## 1. Anti-Goodhart 4-Strata Project-Owned & 5-Strata Full-Repo Partition

To prevent denominator inflation from shared library vendoring, `lean/Vendor/ConstellationCoreSingle.lean` (`v1.5.0`, commit `a48bb7a7f45f06b4008528ef8910ff870c16e7d2`, LF SHA-256 `81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`) is **strictly excluded** from both the Tier-1 numerator and the project-owned denominator (`anti_goodhart_vendor_excluded = true`, enforced by a dedicated hard-negative self-test in `scripts/trust_audit.py`).

### 4-Strata Disjoint Project-Owned Accounting (`18` Code Files)

| Stratum | Classification | Files | Stripped Code LOC | Share of Project LOC |
| :---: | :--- | :---: | :---: | :---: |
| **1** | **Tier-1 Normative Spec** (`lean/ActionCert/Spec/SecuritySpec.lean`) | `1` | `37` | **`0.3847%`** (`<= 5.00%` wall) |
| **2** | **Tier-2 Executable Models** (`lean/ActionCert/Syntax.lean`, `lean/ActionCert/Semantics.lean`) | `2` | `1,104` | `11.4773%` |
| **3** | **Disjoint Machine-Checked Lean Proofs** (`lean/ActionCert/{FixedAndUnique,Preservation,Commutativity,CausalTranslation,HarnessModels}.lean`, `ActionCert.lean`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`) | `9` | `6,288` | `65.3706%` |
| **4** | **Safe Host Python** (`python/{rat_ref,verify_parity}.py`, `python/tests/test_actioncert_parity.py`, `scripts/{build_comparator,trust_audit,verify_all}.py`; zero `eval`/`exec`/`shell=True`/C-FFI) | `6` | `2,190` | `22.7674%` |
| **Total** | **Project-Owned 4-Strata Disjoint Sum** | **`18`** | **`9,619`** | **`100.0000%`** |

### 5-Strata Full-Repository Accounting (`19` Code Files, Including Vendored Canon)

| Stratum | Classification | Files | Stripped Code LOC | Share of Full Repo |
| :---: | :--- | :---: | :---: | :---: |
| **1–4** | Project-Owned Code (`SecuritySpec` + `Syntax`/`Semantics` + Proofs + Safe Host Python) | `18` | `9,619` | `70.0685%` |
| **5** | Vendored Shared Proof Canon (`lean/Vendor/ConstellationCoreSingle.lean` `v1.5.0`, verbatim unmodified) | `1` | `4,109` | `29.9315%` |
| **Total** | **Full-Repository 5-Strata Sum** | **`19`** | **`13,728`** | **`100.0000%`** |

Full-repository Tier-1 ratio (reported strictly for transparency alongside the normative 4-strata ratio `0.3847%`): `37 / 13,728 = 0.2695%`.

---

## 2. Exact Per-File LOC Ledger & `0`-LOC Delta Reconciliation Against `rc trust-audit boundary`

Every LOC count below is sourced programmatically from [`artifacts/trust_boundary_report.json`](../artifacts/trust_boundary_report.json) and matches `rc trust-audit boundary --exclude-dir neg` with **exact `0`-LOC delta** (`13,728 == 13,728` total LOC, `11,538 == 11,538` Lean LOC, `2,190 == 2,190` Python LOC, `0` trust-boundary items, `beta_audit = 0.0%`, `sorry_count = 0`).

| File | Stratum | Stripped Code LOC |
| :--- | :--- | :---: |
| `lean/ActionCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Spec) | `37` |
| `lean/ActionCert/Syntax.lean` | Stratum 2 (Tier-2 Model) | `453` |
| `lean/ActionCert/Semantics.lean` | Stratum 2 (Tier-2 Model) | `651` |
| `lean/ActionCert.lean` | Stratum 3 (Disjoint Proofs) | `9` |
| `lean/VerifyAxioms.lean` | Stratum 3 (Disjoint Proofs) | `255` |
| `lean/Challenge.lean` | Stratum 3 (Disjoint Proofs) | `259` |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Disjoint Proofs) | `369` |
| `lean/ActionCert/FixedAndUnique.lean` | Stratum 3 (Disjoint Proofs) | `646` |
| `lean/ActionCert/Commutativity.lean` | Stratum 3 (Disjoint Proofs) | `655` |
| `lean/ActionCert/HarnessModels.lean` | Stratum 3 (Disjoint Proofs) | `718` |
| `lean/ActionCert/CausalTranslation.lean` | Stratum 3 (Disjoint Proofs) | `1,558` |
| `lean/ActionCert/Preservation.lean` | Stratum 3 (Disjoint Proofs) | `1,819` |
| `scripts/build_comparator.py` | Stratum 4 (Safe Host Python) | `99` |
| `python/tests/test_actioncert_parity.py` | Stratum 4 (Safe Host Python) | `191` |
| `python/verify_parity.py` | Stratum 4 (Safe Host Python) | `280` |
| `scripts/trust_audit.py` | Stratum 4 (Safe Host Python) | `354` |
| `scripts/verify_all.py` | Stratum 4 (Safe Host Python) | `377` |
| `python/rat_ref.py` | Stratum 4 (Safe Host Python) | `889` |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon, Excluded) | `4,109` |

`lean/neg/neg_01..12_*.lean` (`12` intentionally failing negative-control files) are excluded from positive proof counts and verified independently to exit `rc = 1` on genuine Lean elaboration refutation.

---

## 3. Hard-Negative Scanner Self-Tests (`8 / 8` Pass)

`scripts/trust_audit.py --self-test` verifies eight adversarial scanner controls on every run:

1. `anti_goodhart_vendor_excluded`: confirms a `600`-LOC vendored file cannot mask a `20%` project-owned Tier-1 breach.
2. `reject_lean_sorry_after_string_double_dash`: catches a `sorry` placed on the same line after `"--"` inside a Lean string literal.
3. `reject_lean_sorry_after_quote_char_literal`: catches a `sorry` following an escaped Lean character literal `'\"'`.
4. `reject_lean_hole_after_primed_ident`: ensures primed Lean identifiers (`s'`) never open a bogus character literal that masks trailing holes.
5. `reject_lean_native_decide_after_nested_comment`: catches `native_decide` immediately following nested `/- /- ... -/ -/` block comments.
6. `reject_python_eval_after_string_literal`: zero-exemption Python `tokenize` scanner catches live `eval(...)` calls across all `.py` files.
7. `reject_python_shell_true_and_os_system`: catches both `subprocess.run(..., shell=True)` and `os.system(...)` invocations.
8. `accept_benign_python_string_literal`: confirms string literals discussing `eval(...)` or `os.system(...)` do not trigger false positives.

---

## 4. Modeling Boundaries & Explicit Assumptions

1. **Finite Ground Propositional Signatures:** All fluent, action, and module identifiers are finite ground `Nat` indices (`Fluent`, `ActionId`, `ModId`), matching the finite propositional setting of `arXiv:2611.12300` Sections 3–6.
2. **Constructive State Equivalence:** Valuations are total functions `Fluent → Bool`, with semantic state equality expressed over the active signature domain via `AgreeOn dom u v` and active-module set equality via `SameElems K1 K2`. This preserves exact mathematical fidelity to literal-set states while keeping all `127` proofs strictly `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`).
3. **Read-Only Extension Stratification & Checker Scope:** Theorem 2 (`IsReadOnlyExt`) verifies both syntactic conditions (i)–(iv) and semantic unique-determination (`|H_i(X)| = 1`) over any stratified order `qOrd`. The fast polynomial-time gate `checkRatExtension` checks syntactic well-formedness, disjointness, compatibility, head discipline, non-blocking Condition (iii), and non-empty reference initialization; deployments requiring full semantic `|H_i(X)| = 1` certification pair it with Lean's `IsReadOnlyExt` proof obligation.

---

**Attribution & Non-Affiliation:** Independent personal research by Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID `0009-0007-1081-324X` · `https://jordanendres.com`) with AI assistance from Gemini 4 Neon (XHigh); not affiliated with, endorsed by, or sponsored by USTC, Jianmin Ji, DeepSeek, OpenHands, Pi, Elsevier, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
