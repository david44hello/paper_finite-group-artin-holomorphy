<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Reading Guide

To audit the mathematical faithfulness and soundness of this formalization end-to-end, read the files in the following order:

1. **`RegistryChallenge.lean`** — The sole compared theorem `ArtinHolomorphyTarget.artin_holomorphy_core_engines`, stated purely in Mathlib `v4.35.0` with zero custom definitions, zero custom interface structures, and zero custom axioms (`definition_names: []` in `comparator.json`), containing one intentional comparison placeholder.
2. **`RegistrySolution.lean`** — Exact signature-matched proof of `ArtinHolomorphyTarget.artin_holomorphy_core_engines`, assembling all six pillars directly from the unconditional `ArtinHolomorphy` library with zero open proofs and zero custom axioms.
3. **`CLAIM_MAP.tsv` & `PrintAxioms.lean`** — Complete 13-row index mapping the unified target theorem and its 12 supporting unconditional declarations (`T01`–`T12`) to Sections 1–11 of *Finite Group Rules Break the Base-Change Barrier in Artin's (1923) Conjecture*, together with automated `#print axioms` verification.
4. **Unconditional Proof Library (`ArtinHolomorphy/`):**
   - `Core/Basic.lean` — Shared definitions for the five solvable classes, affine sections, symplectic modules, roots of unity, `A₅` and `PSL₂(7)` character data, moment polynomials, `𝔽₃²` line representatives, cyclic affine matrices, and Tate Gauss sums.
   - `Theorems/T01_GroupClassesAndSections.lean` & `T02_StabilizerComparisonAndTowerLimit.lean` & `T03_StrongTransferAssembly.lean` — Pillar 1 proofs (Fitting theory, class inclusions, affine exclusions, converse prime-power Fitting-quotient exponent, Eqs. (3.1), (3.2), (3.4)).
   - `Theorems/T05_PrimitiveFactorsAndSymplecticPlanes.lean` & `T06_PrimitiveBlocksAndSectionalRanks.lean` — Pillar 2 proofs (symplectic module obstructions, `X_3 = 0`, plane-rank bound, modular alternating-form exclusion, Lemma 6.1).
   - `Theorems/T07_RealAxisComparisonAndParseval.lean` — Pillar 3 proofs (Eq. (7.2) mean-square bound, Props. 7.2–7.3, Eq. (7.5) mixed order-12 dichotomy).
   - `Theorems/T04_IcosahedralLiftsAndJointClasses.lean` & `T08_IcosahedralDensitiesAndOuterActions.lean` — Pillar 4 proofs (Eq. (4.2) joint-class positivity, optimal-transport coupling bound, Section 8.6 order-floor bound).
   - `Theorems/T09_CubicFibreMomentsAndHaarIntegrals.lean` & `T10_RankThreeDeterminantAndPSL27.lean` — Pillar 5 proofs (Prop. 9.1 quartic moment barrier `1/6`, exact Haar integrals `> 0.188`, Eq. (9.2) rank-3 cubic barrier `27/16`, `PSL₂(7)` positivity).
   - `Theorems/T11_NoncyclicObstructionF26T.lean` & `T12_CyclicStabilizersAndTateEpsilon.lean` — Pillar 6 proofs (Eqs. (10.1), (10.4), free-orbit cyclic affine stabilizers, `C_4` multiplicity gap, conductor `a ≥ 2` Tate Gauss-sum multiplicativity, Eq. (11.1)).
5. **`formalization.yaml` & `scripts/`** — Metadata, scope disclosure (clearly separating external automorphic and analytic number theory inputs outside this comparison), `scripts/check.sh`, `scripts/audit.py`, and `scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
