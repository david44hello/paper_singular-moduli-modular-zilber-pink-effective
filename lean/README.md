# Algebraic Period, Segre, Pullback, and Cramér Complexity Core — Lean 4 Formalization

This Lean 4.35.0 library formalizes **23 unconditional theorems** (zero external hypotheses, zero custom axioms, zero `sorry` in proof modules) from the 19-page `v1.02` paper *Effective Singular Moduli Equations and Modular Zilber–Pink Hold in Every Dimension*. [Paper archive](https://doi.org/10.5281/zenodo.25076897)

| Printed result | Standalone Comparator targets (`lean/RegistryChallenge.lean`) |
| --- | --- |
| Lemma 3.1(2), eq. (3.2) | `ModularZP.sheet_chart` |
| Lemma 3.1(3), eqs. (3.3)–(3.4) | `ModularZP.frame_identities` |
| Lemma 3.2(5), eqs. (3.14)–(3.15) | `ModularZP.cusp_factor`, `ModularZP.segre_open_chart` |
| Lemma 3.3(1), eq. (3.17) | `ModularZP.quotient_on_conic` |
| Lemma 4.1 (isogeny & CM cases) | `ModularZP.graph_complexity`, `ModularZP.cm_period_line` |
| Lemma 4.2 (cusp exponent) | `ModularZP.cusp_exponent` |

Fifteen additional unconditional theorems in `ModularZP/` establish the one-block Killing trace and cubic period locus, modulo-3 adjoint kernel and residue count, and arbitrary-dimension degree-`6nd` cleared-polynomial pullback equations. Global **Theorems 1.1–1.3** (conditional in the paper on **Theorem 2.1**), **Lemma 2.2** general reductivity, analytic modular-form/`j`-function identifications, Goursat classification, and meromorphic Hecke independence are outside this unconditional release branch and recorded explicitly in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

Run `bash scripts/check.sh` with pinned Lean and Mathlib `v4.35.0` to build and verify all `23` named axiom reports (`PrintAxioms.lean`). Run `lake comparator --config=comparator.json` to compare all `8` standalone headline statements and solutions (`RegistryChallenge.lean`, 103 lines, carries `8` deliberate statement-side `sorry` placeholders; all `11` proof modules under `ModularZP.lean`, `ModularZP/*`, and `RegistrySolution.lean` have zero `sorry` and zero custom axioms). [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv) · [Proof notes](AUDIT_NOTES.md)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
