<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ActionCert v1.0.1: Pure-Init Lean 4.37.0 Verification of Reconfigurable Action Theories for Dynamically Composable Agent Harnesses (arXiv:2611.12300)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# ActionCert: Pure-Init Lean 4.37.0 Verification of Reconfigurable Action Theories (`arXiv:2611.12300`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-128%2F128%20(r%3D1.0)-7C3AED)](artifacts/parity_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.3453%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25638097.svg)](https://doi.org/10.5281/zenodo.25638097)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`)
formal verification and zero-dependency Python reference evaluator for **Jianmin Ji (`arXiv:2611.12300`)**,
*"Reconfigurable Action Theories: A Formal Foundation for Dynamically Composable Agent Harnesses"*.
Consumes verbatim vendored **`ConstellationCore v1.5.0`** across `4` pillars (`CertComb`, `PairwiseWitness`, `Protocol`, `WireJson`; `16` canon refs, `0` duplicates),
certifies all six core RAT theorems (`T1`–`T6`), all sharpness counterexamples, and four executable agent harness models,
and verifies `128/128` Lean-emitted balanced golden vectors bit-for-bit (`r = 1.0`, `0.0` drift).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
|---|---|---|
| **Lean 4.37.0 Proof Tower (`lean/`)** | **47 / 47** Lake jobs (`13` positive modules: `12` project + `1` vendored `ConstellationCore v1.5.0`), **133** project public theorems (`68 []`, `65 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) + **254** canon = **387** total | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **28** anonymous `example`s, **39** `#guard_msgs` pins (`6 []`, `33 [propext]`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Exact Lean-to-Python Golden Parity** | **128 / 128** balanced vectors (`16` each across `8` families) emitted via `ConstellationCore.WireJson`, verified 1:1 against zero-dep `python/rat_ref.py` (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`) | [`artifacts/parity_receipt.json`](artifacts/parity_receipt.json) · [`python/rat_ref.py`](python/rat_ref.py) |
| **Four Executable Agent Harness Models** | **DeepSeek** Table 1 full 7-stage policy plugin, **Pi** echo/plan/MCP search workflows, **OpenHands** independent extension & report retention, and **Connectome Harness2** fail-closed `checkRatExtension` (stratified acyclic + complete-init + Condition iii) & commuting guard composition | [`lean/ActionCert/HarnessModels.lean`](lean/ActionCert/HarnessModels.lean) · [`python/tests/test_actioncert_parity.py`](python/tests/test_actioncert_parity.py) |
| **Anti-Goodhart Dual TCB (`19` Code Files)** | **Tier-1:** `37` LOC (**`0.3453%`** `<= 5.00%` of `10,714` project LOC) · **Tier-2:** `1,104` LOC · **Proofs:** `7,059` LOC · **Safe Host:** `2,514` LOC · **Vendor (`4,109` LOC):** excluded (`14,823` full-repo, `0.2496%`, `0`-LOC delta vs. `rc`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative Controls & Governance Suite** | **12 / 12** lowercase `lean/neg/neg_01..12.lean` genuine kernel refutations (`rc = 1`); **18 / 18** hard-negative `trust_audit` self-tests; **26 / 26** pytest; `0` `ruff` diagnostics; `rc reuse-audit` `PIN_VERIFIED` (`16` refs, `0` duplicates) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`artifacts/verify_all_report.json`](artifacts/verify_all_report.json) |

## Six-Theorem RAT Formal Tower (`lean/ActionCert/`)

| Pillar | Lean Module | Certified Theorems, Sharpness Witnesses & Harnesses (`arXiv:2611.12300`) | Theorems (`[]` / `[propext]`) |
| :---: | :--- | :--- | :---: |
| **Spec** | [`SecuritySpec.lean`](lean/ActionCert/Spec/SecuritySpec.lean) | Tier-1 normative declarative specification (`37` LOC, `0.3453%`, `0` orphaned): `AgreeOn`, `SameElems`, `FixedModuleEquivSpec`, `UniqueClosureSpec`, `UniqueSuccessorSpec`, `ProjectionPreservedSpec`, `LoadOrderCommutesSpec`, `CausalTranslationBijectionSpec`, `ReachableInvariantSpec`, `PairwiseNonInterferenceSpec`, `WireJsonLfSafeSpec` | Spec (`0`) |
| **Core** | [`Syntax.lean`](lean/ActionCert/Syntax.lean) + [`Semantics.lean`](lean/ActionCert/Semantics.lean) | Ground propositional causal theories, reduct `T^I`, causal explanation `CE(T)`, RAT configurations `<K, s>`, static closure `Cl_K(X)`, `singleStepTheory`, `ratStep`, `PairwiseWitness` disjointness, `Protocol` reachability & no-unload monotonicity | `43` (`29` / `14`) |
| **T1–T2** | [`FixedAndUnique.lean`](lean/ActionCert/FixedAndUnique.lean) | **T1 (Prop. 1 & Cor. 1):** Fixed-`K` equivalence & multi-step trace lift + reconf sharpness witness; **T2 (Props. 2–3):** Acyclic static closure uniqueness (`\|Cl_K(X)\| <= 1`), constructive `evalAcyclicStep` completeness, unique successor + cyclic two-closure witness | `22` (`15` / `7`) |
| **T3–T4** | [`Preservation.lean`](lean/ActionCert/Preservation.lean) | **T3 (Def. 5, Lem. 1, Thm. 1):** Independent extension closure product & exact load/action projection preservation + Sec. 5.3 shared-policy blocker; **T4 (Thm. 2):** Read-only `extM` admissibility, action projection, `load(M)` image inclusion/nonemptiness + Cond. (iii) blocking violation | `26` (`12` / `14`) |
| **T5** | [`Commutativity.lean`](lean/ActionCert/Commutativity.lean) | **T5 (Thm. 3):** Jointly independent module-load commutativity `Post_{M;N}(C) = Post_{N;M}(C) ≠ ∅`, Tier-1 `LoadOrderCommutesSpec` (`thm3_satisfies_spec`) + Sec. 5.5 **Witness A** (missing Hyp. iv) and **Witness B** (`unload(M); load(M)` non-restoration) | `9` (`4` / `5`) |
| **T6** | [`CausalTranslation.lean`](lean/ActionCert/CausalTranslation.lean) | **T6 (Def. 6, Thm. 5, Cors. 2–3):** Exact `h`-step RAT execution iff `CE(Gamma_h)` bijection (`thm5_satisfies_spec` / `CausalTranslationBijectionSpec`), fixed-module translation, model-level bounded planning `GammaPlanIsCE` + dropped `vis(f)` phantom-inertia counterexample | `13` (`1` / `12`) |
| **H1–H4** | [`HarnessModels.lean`](lean/ActionCert/HarnessModels.lean) | **DeepSeek** Table 1 7-stage trace, **Pi** echo/plan/MCP search, **OpenHands** T3 independent report retention + `ValidRATSystem`, **Connectome Harness2** T4 `skill_ro` + T5 `audit`/`cache` + acyclic inhabitants + fail-closed `checkRatExtension`, `WireJson` LF hygiene & unified pack | `20` (`7` / `13`) |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (`actioncert-frontier/`)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --strict --no-write
python -B scripts/trust_audit.py --self-test --pretty --write artifacts/trust_boundary_report.json
python -B scripts/verify_all.py --strict --skip-lean-build
pytest python/tests/ -v -p no:cacheprovider
ruff check --no-cache python/ scripts/
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, negative controls, Python golden-vector parity checks, and `5/5` independent kernel replays were machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by USTC, Jianmin Ji, DeepSeek, OpenHands, Pi, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
