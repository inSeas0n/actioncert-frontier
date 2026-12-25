# ActionCert Anti-Goodhart Dual-TCB & Modeling Boundary Audit

**Repository:** `actioncert-frontier` (`v1.0.1`, `2026-12-25`) · **Lean Toolchain:** `leanprover/lean4:v4.37.0` (Pure-`Init`, `0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly `<= {propext}`) · **Hardware:** `0 B` GPU.

---

## 1. Anti-Goodhart 4-Strata Project-Owned & 5-Strata Full-Repo Partition

To prevent denominator inflation from shared library vendoring, `lean/Vendor/ConstellationCoreSingle.lean` (`v1.5.0`, commit `a48bb7a7f45f06b4008528ef8910ff870c16e7d2`, LF SHA-256 `81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`) is **strictly excluded** from both the Tier-1 numerator and the project-owned denominator (`anti_goodhart_vendor_excluded = true`, enforced by a dedicated hard-negative self-test in `scripts/trust_audit.py`).

### 4-Strata Disjoint Project-Owned Accounting (`18` Code Files)

| Stratum | Classification | Files | Stripped Code LOC | Share of Project LOC |
| :---: | :--- | :---: | :---: | :---: |
| **1** | **Tier-1 Normative Spec** (`lean/ActionCert/Spec/SecuritySpec.lean`) | `1` | `37` | **`0.3453%`** (`<= 5.00%` wall) |
| **2** | **Tier-2 Executable Models** (`lean/ActionCert/Syntax.lean`, `lean/ActionCert/Semantics.lean`) | `2` | `1,104` | `10.3043%` |
| **3** | **Disjoint Machine-Checked Lean Proofs** (`lean/ActionCert/{FixedAndUnique,Preservation,Commutativity,CausalTranslation,HarnessModels}.lean`, `ActionCert.lean`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`) | `9` | `7,059` | `65.8858%` |
| **4** | **Safe Host Python** (`python/{rat_ref,verify_parity}.py`, `python/tests/test_actioncert_parity.py`, `scripts/{build_comparator,trust_audit,verify_all}.py`; zero `eval`/`exec`/`shell=True`/C-FFI) | `6` | `2,514` | `23.4646%` |
| **Total** | **Project-Owned 4-Strata Disjoint Sum** | **`18`** | **`10,714`** | **`100.0000%`** |

### 5-Strata Full-Repository Accounting (`19` Code Files, Including Vendored Canon)

| Stratum | Classification | Files | Stripped Code LOC | Share of Full Repo |
| :---: | :--- | :---: | :---: | :---: |
| **1–4** | Project-Owned Code (`SecuritySpec` + `Syntax`/`Semantics` + Proofs + Safe Host Python) | `18` | `10,714` | `72.2796%` |
| **5** | Vendored Shared Proof Canon (`lean/Vendor/ConstellationCoreSingle.lean` `v1.5.0`, verbatim unmodified) | `1` | `4,109` | `27.7204%` |
| **Total** | **Full-Repository 5-Strata Sum** | **`19`** | **`14,823`** | **`100.0000%`** |

Full-repository Tier-1 ratio (reported strictly for transparency alongside the normative 4-strata ratio `0.3453%`): `37 / 14,823 = 0.2496%`.

---

## 2. Exact Per-File LOC Ledger & `0`-LOC Delta Reconciliation Against `rc trust-audit boundary`

Every LOC count below is sourced programmatically from [`artifacts/trust_boundary_report.json`](../artifacts/trust_boundary_report.json) and matches `rc trust-audit boundary --exclude-dir neg` with **exact `0`-LOC delta** (`14,823 == 14,823` total LOC, `12,309 == 12,309` Lean LOC, `2,514 == 2,514` Python LOC, `0` trust-boundary items, `beta_audit = 0.0%`, `sorry_count = 0`).

| File | Stratum | Stripped Code LOC |
| :--- | :--- | :---: |
| `lean/ActionCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Spec) | `37` |
| `lean/ActionCert/Syntax.lean` | Stratum 2 (Tier-2 Model) | `453` |
| `lean/ActionCert/Semantics.lean` | Stratum 2 (Tier-2 Model) | `651` |
| `lean/ActionCert.lean` | Stratum 3 (Disjoint Proofs) | `9` |
| `lean/VerifyAxioms.lean` | Stratum 3 (Disjoint Proofs) | `267` |
| `lean/Challenge.lean` | Stratum 3 (Disjoint Proofs) | `286` |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Disjoint Proofs) | `369` |
| `lean/ActionCert/FixedAndUnique.lean` | Stratum 3 (Disjoint Proofs) | `646` |
| `lean/ActionCert/Commutativity.lean` | Stratum 3 (Disjoint Proofs) | `676` |
| `lean/ActionCert/HarnessModels.lean` | Stratum 3 (Disjoint Proofs) | `992` |
| `lean/ActionCert/Preservation.lean` | Stratum 3 (Disjoint Proofs) | `1,819` |
| `lean/ActionCert/CausalTranslation.lean` | Stratum 3 (Disjoint Proofs) | `1,995` |
| `scripts/build_comparator.py` | Stratum 4 (Safe Host Python) | `99` |
| `python/verify_parity.py` | Stratum 4 (Safe Host Python) | `286` |
| `python/tests/test_actioncert_parity.py` | Stratum 4 (Safe Host Python) | `291` |
| `scripts/verify_all.py` | Stratum 4 (Safe Host Python) | `377` |
| `scripts/trust_audit.py` | Stratum 4 (Safe Host Python) | `519` |
| `python/rat_ref.py` | Stratum 4 (Safe Host Python) | `942` |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon, Excluded) | `4,109` |

`lean/neg/neg_01..12_*.lean` (`12` intentionally failing negative-control files) are excluded from positive proof counts and verified independently to exit `rc = 1` on genuine Lean elaboration refutation.

---

## 3. Hard-Negative Scanner Self-Tests (`18 / 18` Pass)

`scripts/trust_audit.py --self-test` verifies eighteen adversarial and benign-control checks on every run (hardened Lean raw/interpolated-string & trust-bypass lexer + Python `ast.parse` security visitor):

1. `anti_goodhart_vendor_excluded`: confirms a `600`-LOC vendored file cannot mask a `20%` project-owned Tier-1 breach.
2. `reject_lean_sorry_after_string_double_dash`: catches a `sorry` placed on the same line after `"--"` inside a Lean string literal.
3. `reject_lean_sorry_after_quote_char_literal`: catches a `sorry` following an escaped Lean character literal `'\"'`.
4. `reject_lean_hole_after_primed_ident`: ensures primed Lean identifiers (`s'`) never open a bogus character literal that masks trailing holes.
5. `reject_lean_native_decide_after_nested_comment`: catches `native_decide` immediately following nested `/- /- ... -/ -/` block comments.
6. `reject_lean_sorry_in_interpolated_string`: catches live `sorry` embedded inside Lean `s!"...{sorry}..."` string interpolations.
7. `reject_lean_sorry_in_format_interpolated_string`: catches live `sorry` embedded inside Lean `f!"...{sorry}..."` (`Std.Format` / generic `<ident>!"`) interpolations.
8. `reject_lean_sorry_after_raw_string_backslash`: catches `sorry` immediately after raw string `r#"\"#` (where backslashes do not escape `"`).
9. `reject_lean_axiom_unsafe_implemented_by_extern`: catches `axiom`, `unsafe`, `@[implemented_by ...]`, and `@[extern ...]`.
10. `accept_benign_lean_interp_raw_and_print_axioms`: confirms benign `s!"ord:{id}"`, raw strings containing hole words, and `#print axioms` do not false-positive.
11. `reject_python_eval_after_string_literal`: `ast.parse` scanner catches live `eval(...)` calls across all `.py` files.
12. `reject_python_multiline_eval_call`: catches `eval(\n"1 + 1"\n)` spanning multiple lines.
13. `reject_python_from_os_import_system`: catches `from os import system` (including aliased calls).
14. `reject_python_aliased_os_system`: catches `import os as o; o.system(...)`.
15. `reject_python_builtins_eval_and_ctypes`: catches `builtins.eval(...)` aliases and C-FFI `ctypes` imports.
16. `reject_python_shell_true_and_os_system`: catches multiline `subprocess.run(..., shell=(True))` and `os.system(...)`.
17. `reject_python_alias_eval_star_import_and_kwargs_shell`: catches bare `f = eval` aliasing, `from os import *`, and `**{"shell": True}` keyword unpacking.
18. `accept_benign_python_string_literal`: confirms string literals discussing `eval(...)` or `os.system(...)` do not trigger false positives.

---

## 4. Modeling Boundaries & Explicit Assumptions

1. **Finite Ground Propositional Signatures:** All fluent, action, and module identifiers are finite ground `Nat` indices (`Fluent`, `ActionId`, `ModId`), matching the finite propositional setting of `arXiv:2611.12300` Sections 3–6.
2. **Constructive State Equivalence:** Valuations are total functions `Fluent → Bool`, with semantic state equality expressed over the active signature domain via `AgreeOn dom u v` and active-module set equality via `SameElems K1 K2`. This preserves exact mathematical fidelity to literal-set states while keeping all `133` proofs strictly `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`).
3. **Read-Only Extension Stratification & Checker Scope:** Theorem 2 (`IsReadOnlyExt`) verifies both syntactic conditions (i)–(iv) and semantic unique-determination (`|H_i(X)| = 1`) over any stratified order `qOrd`. The fast polynomial-time gate `checkRatExtension` enforces syntactic well-formedness, disjointness, compatibility, syntactic stratification (`Fl(ψ) ⊆ F0 ∪ P ∪ qOrd.take i`), Kahn static-dependency acyclicity (rejecting private and shared-interface cycles), head discipline, non-blocking Condition (iii), and `CompleteLitList` reference initialization; deployments requiring full semantic `|H_i(X)| = 1` certification pair it with Lean's `IsReadOnlyExt` proof obligation.

---

**Attribution & Non-Affiliation:** Independent personal research by Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID `0009-0007-1081-324X` · `https://jordanendres.com`) with AI assistance from Gemini 4 Neon (XHigh); not affiliated with, endorsed by, or sponsored by USTC, Jianmin Ji, DeepSeek, OpenHands, Pi, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
