# Proof notes for the frozen v1.02 paper

## Unconditional algebraic core

This release branch formalizes the unconditional algebraic period-chart, level-3 Segre, degree-6
`j`-pullback, Cramér complexity, and cusp-exponent lemmas from the 19-page `v1.02` paper:

- **One-block period geometry (`Lattice.lean`, `Period.lean`, `Frame.lean`, `Congruence.lean`):**
  Computes the Killing form in the `(H, E, F)` basis via matrix trace, proves the cubic adjoint
  equation and positive-definite Cartan form cut out the determinant quadric, identifies the
  upper-sheet connected component with its unique upper-half-plane chart (`sheet_chart`), verifies
  the holomorphic frame eigenvalue, Hermitian Killing norm `16 y²`, and `SL₂(ℝ)` Möbius covariance
  (`frame_identities`), and determines the modulo-3 adjoint kernel `{±I}` and 12 residue classes.
- **All-`n` level-3 Segre model & degree-6 pullback (`Segre.lean`, `Quotient.lean`, `Pullback.lean`):**
  Proves Equation `(3.15)` (`cusp_factor`) and characterizes the exact open affine Segre chart for
  every dimension `n` (`segre_open_chart`). On the open conic, verifies Equation `(3.17)`
  (`quotient_on_conic`), proves all sliced denominators are nonzero on the Segre chart, and proves
  denominator clearing for arbitrary multivariate polynomials preserves the zero locus with total
  degree bounded by `6nd` (`cleared_homogeneous`, `cleared_degree`, `cleared_zero_iff`).
- **Cramér complexity & cusp exponent (`Graph.lean`, `CM.lean`, `Quotient.lean`):**
  Proves exact primitive-denominator divisibility and `N² ≤ 27 w⁶` for integral graph columns
  (`graph_complexity`), discriminant bound `|4(a²+bc)| ≤ 4 w²` and lattice endomorphism for
  integral CM period lines (`cm_period_line`), and uniqueness of the maximal cusp exponent at
  `diag(N, 1)` (`cusp_exponent`).

## Scope boundary

Global **Theorems 1.1–1.3** (which depend in the paper on **Theorem 2.1**), **Lemma 2.2** general
reductivity, multi-block Lie-group classifications, analytic modular-form/`j`-function
identifications, Goursat graph-block classification, and meromorphic Hecke independence sit outside
this unconditional release branch.
