# An explicit quadratic description of the open level-3 Segre chart in every dimension

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_singular-moduli-modular-zilber-pink-effective).

A family of quadratic equations and one nonvanishing condition characterize the open level-3 Segre chart in every dimension. The selected theorem proves both directions for complex tensors. The other 22 library results include period, pullback and arithmetic calculations. The global intersection theorems remain outside this formalization.

The [proof guide](WHAT_TO_READ.md) explains the assumptions and the argument.

## How to verify

Install Lean through elan, Python 3, ripgrep and the SHA-256 utilities from
GNU Coreutils. From this directory run

```sh
bash scripts/check.sh
```

The script builds the library and the comparison files, checks the frozen
statements and audits the axioms. The expected last line is

```text
Verified 23 named axiom reports, including all 1 compared declarations.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
