# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.02`
manuscript (*Effective Singular Moduli Equations and Modular Zilber–Pink Hold in Every Dimension*,
Dave Goel, December 10, 2026, 19 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `8` declarations in `comparator.json` belong to namespace `ModularZP`, are **100% unconditional**
(zero external hypotheses), are checked with exact definition matching (`"definition_names": []`),
and depend strictly on Mathlib and Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Lemma 3.1(2) — Determinant Quadric Component & Chart (`ModularZP.sheet_chart`):**
   Connected component of the base point `period 0 1` in `sheet = {v | v 0 ^ 2 + v 1 * v 2 = -1/4}`
   equals `{v ∈ sheet ∧ 0 < v 2}` with unique upper-half-plane chart `(x, y)` (`y > 0`).
2. **Lemma 3.1(3) — Holomorphic Frame Identities (`ModularZP.frame_identities`):**
   In one `sl₂` block, `[complexStructure x y, frame z] = i • frame z`, Killing norm
   `4 * tr(frame (star z) * frame z) = 16 y²`, and `SL₂(ℝ)` acts by the squared Möbius factor.
3. **Lemma 3.2(5) — Level-3 Segre Open Chart (`ModularZP.cusp_factor`, `ModularZP.segre_open_chart`):**
   Exact signed cusp-quadratic factorization on scaled decomposable complex tensors and exact all-`n`
   affine chart characterization `(quadrics X ∧ cuspQuad X ≠ 0) ↔ ∃ s ≠ 0, ∃ t, (∀ i, t i ^ 3 ≠ 1) ∧ ...`.
4. **Lemma 3.3(1) — Degree-6 `j`-Quotient (`ModularZP.quotient_on_conic`):**
   Whenever `x * z = y²` and `(x * y - z²)³ ≠ 0`, proves `z ≠ 0`, `(y/z)³ ≠ 1`, and the exact
   rational-function identity `27 (y/z)³ ((y/z)³ + 8)³ / ((y/z)³ - 1)³`.
5. **Lemma 4.1 — Cramér Complexity Bounds (`ModularZP.graph_complexity`, `ModularZP.cm_period_line`):**
   For three integral graph columns bounded by `w`, proves `N = ps - qr` is the exact primitive
   denominator of `adjNumerator`, divides `U.det`, and satisfies `N² ≤ 27 w⁶`; for an integral CM
   period line with `|b|, |c| ≤ w`, proves `c ≠ 0`, `c z² - 2 a z - b = 0`, `4(a² + bc) < 0`,
   `|4(a² + bc)| ≤ 4 w²`, and `c z ∈ End(ℤ z + ℤ)`.
6. **Lemma 4.2 — Maximal Cusp Exponent (`ModularZP.cusp_exponent`):**
   Among normalized positive upper-triangular representatives (`0 < A, 0 < D, B < D, A * D ≤ N`),
   proves `(A : ℚ)/D ≤ N` with equality iff `A = N ∧ B = 0 ∧ D = 1`.

## 2. Supporting Unconditional Modules (`ModularZP/`, `15` Additional Audited Theorems)

All `11` zero-sorry proof modules (`ModularZP.lean`, `9` `ModularZP/*` submodules,
`RegistrySolution.lean`, `13` `.lean` files total, `23/23` public theorems) build strictly on
`[propext, Classical.choice, Quot.sound]`:
- `Lattice.lean` (`killing_trace`, `ad_cubic`), `Period.lean` (`period_locus_eq_sheet`,
  `period_domain_eq_upper`), `Congruence.lean` (`adjoint_kernel_three`, `integral_adjoint_level`,
  `adjoint_residue_count`), `Quotient.lean` (`numerator_homogeneous`, `denominator_homogeneous`),
  `Pullback.lean` (`segre_quotients`, `segre_cleared_zero`, `cleared_homogeneous`,
  `cleared_degree`, `cleared_evaluation`, `cleared_zero_iff`).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`: global **Theorems 1.1–1.3** (conditional in the paper on
**Theorem 2.1**), **Lemma 2.2** general reductivity, `n`-block Lie-group and frame classifications,
analytic modular-form/`j`-function identifications, Goursat classification, and meromorphic Hecke
independence.

## 4. Verification

Run `bash scripts/check.sh` to verify frozen statement hashes, zero forbidden keywords, full build,
and all `23` named axiom reports in `PrintAxioms.lean`. Run `bash scripts/kernel_replay.sh` for
six-checker kernel export replay, and `lake comparator --config=comparator.json` for standalone
statement comparison of all `8` headline targets.
