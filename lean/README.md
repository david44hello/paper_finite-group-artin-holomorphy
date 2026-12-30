<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Artin Holomorphy Core Engines (Lean 4.35.0)

Standalone, zero-custom-definition pure-Mathlib `v4.35.0` formalization of the six unconditional mathematical pillars of Sections 1–11 of *Finite Group Rules Break the Base-Change Barrier in Artin's (1923) Conjecture* ([Concept DOI `10.5281/zenodo.25184837`](https://doi.org/10.5281/zenodo.25184837)).

## Quick Verification

From this `lean/` directory (with Lean `v4.35.0` via `elan` and Mathlib `v4.35.0` fetched):

```bash
bash scripts/check.sh
```

This checks:
1. `sha256sum -c FROZEN_STATEMENTS_SHA256SUMS` (frozen statements, proof modules, claim map, axiom probe, and comparator config).
2. `python3 -B scripts/audit.py --scan` (zero forbidden constructs across all `.lean` files; sole intentional `sorry` in `RegistryChallenge.lean`).
3. `lake build ArtinHolomorphy RegistrySolution RegistryChallenge` (cold compilation in `module` mode).
4. `python3 -B scripts/audit.py` (`lake env lean PrintAxioms.lean` confirming all 13 mapped declarations depend strictly on `[propext, Classical.choice, Quot.sound]`).

## Independent Kernel Replay

To replay compiled `.olean` modules through native `leanchecker` and full-export checkers:

```bash
bash scripts/kernel_replay.sh run
bash scripts/kernel_replay.sh verify
```

## Layout

- `RegistryChallenge.lean` — Zero-custom-definition pure-Mathlib target theorem `ArtinHolomorphyTarget.artin_holomorphy_core_engines` (sole intentional `sorry`).
- `RegistrySolution.lean` — Complete proof of `ArtinHolomorphyTarget.artin_holomorphy_core_engines` from `ArtinHolomorphy`.
- `comparator.json` — Comparator specification (`definition_names: []`, `enable_nanoda: true`, standard axioms only).
- `ArtinHolomorphy/` — Unconditional pure-Mathlib library (`Core/Basic.lean` and `Theorems/T01` through `T12`).
- `CLAIM_MAP.tsv`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS`, `formalization.yaml`, `WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
