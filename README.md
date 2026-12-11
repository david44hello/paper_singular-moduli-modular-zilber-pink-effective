# Effective Singular Moduli Equations and Modular Zilber–Pink — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.02 (December 10, 2026)  
**Paper:** *Effective Singular Moduli Equations and Modular Zilber–Pink Hold in Every Dimension* (19 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25076896 (v1.02: https://doi.org/10.5281/zenodo.25076897)  
**Hexagon:** https://hexagonmath.org/2612.01194

## Scope of the Lean 4 Formalization

This branch carries a **100% unconditional** Apache-2.0 Lean 4.35.0 formalization of **23 theorems** across **11 zero-sorry proof modules** (`lean/ModularZP.lean`, `9` submodules under `lean/ModularZP/`, and `lean/RegistrySolution.lean`; `13` `.lean` files total) from *Effective Singular Moduli Equations and Modular Zilber–Pink Hold in Every Dimension* (`v1.02`):

- **Eight standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 103 lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, `8` deliberate statement-side `sorry` placeholders):**
  1. **Lemma 3.1(2), eq. (3.2) — Period Quadric Component & Chart (`1` target):** `ModularZP.sheet_chart` (connected component of base point `J₀` in the real determinant quadric equals `{v ∈ sheet ∧ 0 < v 2}` with unique upper-half-plane chart `(x, y)`).
  2. **Lemma 3.1(3), eqs. (3.3)–(3.4) — Holomorphic Frame Identities (`1` target):** `ModularZP.frame_identities` (`[J(z), B_hol(z)] = i B_hol(z)`, Hermitian Killing norm `16 y²`, and `SL₂(ℝ)` Möbius covariance).
  3. **Lemma 3.2(5), eqs. (3.14)–(3.15) — All-`n` Level-3 Segre Open Chart (`2` targets):** `ModularZP.cusp_factor` (exact signed cusp-quadratic factorization on decomposable tensors) and `ModularZP.segre_open_chart` (exact characterization of the quadratic equations with `cuspQuad X ≠ 0` in arbitrary dimension `n`).
  4. **Lemma 3.3(1), eq. (3.17) — Degree-6 `j`-Quotient (`1` target):** `ModularZP.quotient_on_conic` (homogeneous degree-6 quotient equals `27 (y/z)³ ((y/z)³ + 8)³ / ((y/z)³ - 1)³` on every scaled point of the open conic).
  5. **Lemma 4.1 — Cramér Complexity Dictionary (`2` targets):** `ModularZP.graph_complexity` (exact primitive denominator of `Ad(g)`, Cramér divisibility `N ∣ U.det`, and squared Hadamard bound `N² ≤ 27 w⁶`) and `ModularZP.cm_period_line` (integral period line yields quadratic with `|4(a²+bc)| ≤ 4 w²` and lattice endomorphism).
  6. **Lemma 4.2 — Maximal Cusp Exponent (`1` target):** `ModularZP.cusp_exponent` (unique extremal normalized upper-triangular representative `diag(N, 1)`).
- **Fifteen supporting unconditional theorems (`lean/ModularZP/`):** establish the one-block Killing trace and cubic period locus (`killing_trace`, `ad_cubic`, `period_locus_eq_sheet`, `period_domain_eq_upper`), modulo-3 adjoint kernel and residue count (`adjoint_kernel_three`, `integral_adjoint_level`, `adjoint_residue_count`), and arbitrary-dimension degree-`6nd` cleared-polynomial pullback equations (`numerator_homogeneous`, `denominator_homogeneous`, `segre_quotients`, `segre_cleared_zero`, `cleared_homogeneous`, `cleared_degree`, `cleared_evaluation`, `cleared_zero_iff`).

All `11` proof modules (`ModularZP.lean`, `ModularZP/*`, `RegistrySolution.lean`) build with **zero `sorry`, zero custom Lean axioms, and zero `native_decide`**, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing `8` deliberate `sorry` placeholders.

**Not formalized in Lean:** Global **Theorems 1.1–1.3** (conditional in the paper on **Theorem 2.1**), **Lemma 2.2** general reductivity, `n`-block Lie-group and frame classifications, analytic modular-form and `j`-function identifications, Goursat graph-block classification, endomorphism-order discriminant divisibility, and meromorphic Hecke independence.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`ModularZP/`, `9` submodules + `ModularZP.lean`), standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `AUDIT_NOTES.md`, `WHAT_TO_READ.md`, and verification scripts (`scripts/check.sh`, `scripts/kernel_replay.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
