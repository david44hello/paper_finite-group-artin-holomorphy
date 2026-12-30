# Finite Group Rules Break the Base-Change Barrier in Artin's (1923) Conjecture

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v1.03` (December 14, 2026)  
**Zenodo Concept DOI:** https://doi.org/10.5281/zenodo.25184837  
**Hexagon:** https://hexagonmath.org/2612.02011  
**MSC 2020:** Primary 11F70, 11R42; Secondary 11F66, 11F80, 20C15, 20D10

## Abstract

Let $L/F$ be a finite solvable Galois extension of number fields. We establish group-theoretic criteria for strong isobaric base change of cuspidal representations in ranks two and three between arbitrary nested intermediate fields, prescribing every local parameter with unrestricted infinity types: for $\{2,3\}$-groups, Fitting-quotient exponent dividing $6$ suffices in rank two and dividing $12$ suffices for essentially self-dual rank three. The proof compares Sylow descents and detects a hidden determinant via Rankin--Selberg poles. We apply this to ordinary icosahedral Artin $L$-functions over fields with complex places: given initial, resp. upstairs, binary matches, we prove entireness for all four nontrivial irreducibles in class $\mathcal{O}$ and density-one nonsplit-prime simultaneous agreement in odd $q$-group descent ($q \ge 7$). We also prove local solvable Artin holomorphy criteria in degrees dividing $6$ and $12$ without real-zero hypotheses, and show that failure of ternary base change for $\mathbb{F}_2^6 \rtimes T$ forces every zero of a family of completed standard $L$-functions to have multiplicity divisible by three.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_finite-group-artin-holomorphy/tree/main/lean (preserved verbatim from tag `v2.01`; checked with Lean 4, lake comparator, and nanoda). This is a partial formalization covering selected unconditional algebraic and combinatorial core pillars of Sections 1–11 (13 mapped declarations in `ArtinHolomorphy`, with no custom Lean axioms). The full automorphic, Artin holomorphy, and base-change theorems of the paper are not formalized here. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope.

Theorem numbers as in version 1 of the paper.

## Files

- `solvable_artin_holomorphy_102_1B_v1.03_dbb2ce32.pdf` — Preprint PDF (`42` pages, `v1.03`, pure theory)
- `solvable_artin_holomorphy_102_1B_v1.03.tex` — LaTeX source (`v1.03`)
- `figures/` — Vector PDF figures (`fig1_artin_landscape_102_1B.pdf`, `fig2_density_and_moments_102_1B.pdf`, `fig3_group_classes_and_obstruction_102_1B.pdf`)
- `lean/` — Partial Lean 4 formalization (`ArtinHolomorphy`; preserved verbatim from tag `v2.01`).

## Rights

- **Paper, LaTeX source, and figures:** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
