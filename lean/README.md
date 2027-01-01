<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

This is a partial formalization. The central lower bounds for the total Betti number remain open in Lean. The results on powers use explicit chain and operation data. The [claim map](CLAIM_MAP.tsv) distinguishes complete numbered results from individual deductions.

The 53 formal statements include 38 direct proofs and fifteen conditional deductions. Some of these deductions assume steps of the paper’s own proof, including the operator algebra, spectral decomposition and transfer data in Section 3, cochain and product data in Sections 18 and 19, the support bound and mixed equations for a top summand in Section 22, and the flag, transfer and lowering data in Section 26. The deductions in Sections 4 and 5 use cochain models, operation formulas and letter hypotheses. The guide lists these assumptions and the steps they support.

| Check | Scope | Result |
| --- | --- | --- |
| Lean 4 | Proofs of the 53 selected statements | Passed |
| nanoda | Kernel replay of their exported proofs | Passed |
| Comparator | Agreement with the 53 standalone statements | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_carlsson_rank_quadratic_generators_odd_primes/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# With Odd-Prime Radical-Layer and Steenrod Criteria, Carlsson's (1986) Rank Conjecture Holds

Dave Goel

[Paper, version 1](https://doi.org/10.5281/zenodo.25821389) · [Proof guide](WHAT_TO_READ.md) · [Lean statements](RegistryChallenge.lean)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_carlsson_rank_quadratic_generators_odd_primes).

## Coverage

The proofs cover Theorems 3.1, 8.6, 18.5, 18.6, 20.4, 20.8, 21.7 and 22.2, Corollaries 8.7, 18.3, 20.2, 20.9 and 21.8, and Lemmas 3.3, 16.1, 16.3, 19.8, 20.1, 20.5, 21.3 and 22.1. The other comparisons concern parts of Theorems 3.2, 4.7, 4.8, 5.1, 5.2, 19.7, 19.10, 22.3, 26.1, 26.2, 26.3 and 26.4, Lemmas 3.4, 13.1, 18.1, 18.2 and 18.9, Proposition 4.6 and Corollaries 4.9 and 19.9. The guide describes these parts and their limits. Other numbered results remain outside this formalization.

## How to verify

Install [Elan](https://github.com/leanprover/elan) and Git. In this folder, run

```sh
./scripts/check.sh
```

The project pins Lean and Mathlib to version 4.37.1. The command builds the proof library, prints the selected statements and their axioms, and runs Comparator. Each proof uses only Lean's standard axioms of propositional extensionality, classical choice and quotient soundness. A successful comparison ends with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved.
