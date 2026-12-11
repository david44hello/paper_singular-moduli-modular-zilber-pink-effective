# How to read the open Segre chart theorem

Start with `ModularZP.segre_open_chart` in [Segre.lean](ModularZP/Segre.lean).
It is the only statement selected for comparison. It proves the algebraic part
of Lemma 3.2(5) of the [paper](https://doi.org/10.5281/zenodo.25076897).

## What do the equations recognize?

Fix a natural number n. A complex tensor X has one coordinate X(a) for each
n-tuple a with entries 0, 1 or 2. The theorem gives a test for writing it as

    X(a) = s ∏ᵢ tᵢ^(2−aᵢ),    s ≠ 0,    tᵢ³ ≠ 1 for all i.

The test has two parts.

1. For every coordinatewise equality a+b = c+d, require X(a)X(b) = X(c)X(d).
   These are the relations (3.13). Identical products just give a tautology.
2. Require the signed quadratic Q₁ in (3.14) to be nonzero. In each position
   choose the pair (0,1) with sign +1 or (2,2) with sign −1. Multiply the
   signs and the two resulting tensor entries, then sum over all choices.

For n = 1 the test says xz = y² and xy − z² ≠ 0. Hence z ≠ 0, and taking
s = z and t = y/z gives (x,y,z) = s(t²,t,1) with t³ ≠ 1.

In arbitrary dimension the proof picks a nonzero tensor entry. The quadratic
relations reconstruct X from slices through that entry. Each slice lies on
the same conic. The factorization of Q₁ rules out zero final coordinates
and parameters with cube equal to one. Conversely, substituting the product
formula proves the relations and gives Q₁(X) = s² ∏ᵢ(tᵢ³ − 1).

## Other results in the library

- **Period geometry.** In one real block, `sheet_chart` identifies the component
  of the base point and its upper-half-plane coordinates. For z = x + iy,
  y > 0, `frame_identities` proves the frame eigenvalue, Killing norm 16y²
  and covariance under SL₂(ℝ).
- **Polynomial pullback.** `cusp_factor` proves the algebraic factorization in
  the first equality of (3.15). For xz = y² and xy − z² ≠ 0,
  `quotient_on_conic` gives the rational identity in the second equality of
  (3.17). If each variable of a polynomial has degree at most d, clearing
  the denominators on the chart preserves its zero set and gives total
  degree at most 6nd.
- **Graph bound.** Take a primitive integral 2 by 2 matrix g with N = det g > 0.
  Let U and V be integral 3 by 3 matrices with det U ≠ 0 and Ad(g) U = V.
  Suppose every entry of U has absolute value at most w. The integral matrix
  `adjNumerator` represents N Ad(g). The least positive common denominator
  of Ad(g) is N. Also N divides det U and N² ≤ 27w⁶.
- **Period line.** For real x, y, k with y > 0 and integers a, b, c satisfying
  period(x,y) = k(a,b,c) and |b|, |c| ≤ w, let z = x + iy. Then c ≠ 0,
  cz² − 2az − b = 0 and multiplication by cz preserves ℤz + ℤ. The quadratic
  has negative discriminant 4(a²+bc) of absolute value at most 4w².
  The comparison with the full endomorphism order remains outside Lean.
- **Cusp exponent.** For natural A, B, D, N with A,D positive, B < D and
  AD ≤ N, the ratio A/D is at most N. Equality holds exactly when
  A = N, B = 0 and D = 1.

The [claim map](CLAIM_MAP.tsv) lists all 23 results. The analytic evaluation
of modular forms, identification with the analytic j-function, meromorphic
independence and global Theorems 1.1–1.3 remain outside the proofs.

## Verification

Run `bash scripts/check.sh` in the Lean project to check the frozen hashes,
build the code and audit the 23 named axiom reports. With Comparator installed,
run `lake comparator --config=comparator.json` for the selected statement.
The proof files use only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. The single placeholder in `RegistryChallenge.lean`
marks the statement for comparison.

The library and standalone solution match the cold build at `15b4a0cb`.
The updated command passed with zero errors and some warnings. The new
comparison selects only `ModularZP.segre_open_chart`.
The earlier definition of `sheet` keeps Lean’s generated names consistent
across the two files. No theorem about `sheet` is selected.
Comparator accepted the selected result in standard, external NanoDa 0.4.32 and
paranoid modes.

The library replay produced 19,137 export records. All seven export checker
runs passed. The script `bash scripts/kernel_replay.sh` runs Lean in default
and paranoid modes, lean4lean, bundled NanoDa, con-leche and con-ron.
Standalone NanoDa 0.4.32 checked the same export separately. The two NanoDa
runs use the same implementation. Both reported a diagnostic while printing
axioms and no typechecking errors.
