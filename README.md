# Finite Group Rules Break the Base-Change Barrier in Artin's (1923) Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/DYBRE.FICML  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25811458  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25184837  
**Hexagon Math:** https://hexagonmath.org/2612.02011

## Abstract

Let L/F be a finite solvable Galois extension of number fields. We establish group-theoretic criteria for strong isobaric base change of cuspidal representations in ranks two and three between arbitrary nested intermediate fields, prescribing every local parameter with unrestricted infinity types: for {2,3}-groups, Fitting-quotient exponent dividing 6 suffices in rank two and dividing 12 suffices for essentially self-dual rank three. The proof compares Sylow descents and detects a hidden determinant via Rankin–Selberg poles. We apply this to ordinary icosahedral Artin L-functions over fields with complex places: given initial, resp. upstairs, binary matches, we prove entireness for all four nontrivial irreducibles in class O and density-one nonsplit-prime simultaneous agreement in odd q-group descent (q ≥ 7). We also prove local solvable Artin holomorphy criteria in degrees dividing 6 and 12 without real-zero hypotheses, and show that failure of ternary base change for 𝔽₂⁶ ⋊ T forces every zero of a family of completed standard L-functions to have multiplicity divisible by three.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_finite-group-artin-holomorphy/tree/main/lean (preserved verbatim from tag `v2.01`; checked with Lean 4, lake comparator, and nanoda). This is a partial formalization covering selected unconditional algebraic and combinatorial core pillars of Sections 1–11 (13 mapped declarations in `ArtinHolomorphy`, with no custom Lean axioms). The full automorphic, Artin holomorphy, and base-change theorems of the paper are not formalized here. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_finite-group-artin-holomorphy/

## Contents

- `paper/solvable_artin_holomorphy_v3.pdf`: the paper (v3, 42 pages).
- `paper/solvable_artin_holomorphy_v3.tex`: its LaTeX source.
- `paper/figures/fig1_artin_landscape.pdf, paper/figures/fig2_density_and_moments.pdf, paper/figures/fig3_group_classes_and_obstruction.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 22:20:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982366** (`2026-12-30 22:24:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
