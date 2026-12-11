# Algebraic scope of the v1.02 paper

Only `ModularZP.segre_open_chart` is compared. The [guide](WHAT_TO_READ.md)
describes how the proof reconstructs the open chart from (3.13) and (3.14).
The equations include tautologies when the two products coincide. These
place no restriction on the locus.

The library proves the first equality of (3.15) as a factorization for
scaled decomposable tensors. It proves the second equality of (3.17)
as a rational identity on the open conic. Evaluating modular forms and
identifying the analytic j-function are separate steps in the paper.

The [claim map](CLAIM_MAP.tsv) gives the exact hypotheses for the one-block
frame, graph determinant and quadratic discriminant calculations. The
lattice endomorphism does not by itself give the discriminant divisibility
for the full endomorphism order. The cusp exponent inequality does not
establish meromorphic independence. Theorems 1.1–1.3 remain outside Lean.
