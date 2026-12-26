# Boltzmann's Ergodic Hypothesis Holds for Equal-Sized Hard Balls in Any Roomy Rectangular Box

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/QVVQK.VCQJS  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25651131  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25651130

## Abstract

We prove ergodicity, under a geometric condition, for a gas of N ≥ 2 hard balls of equal radius r and arbitrary positive masses that move in a rectangular container of dimension ν ≥ 2 and collide elastically with each other and with the walls. Each axis of the container is either bounded by two hard walls or periodic, in any combination. We fix the energy, and on the periodic axes we also set the total momentum to zero and factor out common translations. The resulting flow is completely hyperbolic, ergodic, K-mixing and Bernoulli. The condition concerns every system obtained by keeping at least two of the balls and unfolding any subset of the wall axes into periodic ones, including the original system. Its configuration space must have nonempty connected interior, and at each boundary point the inward normals of all active contacts, with balls and with walls, must be positively independent, that is, no nontrivial nonnegative combination of them vanishes. When two balls touch in several ways around the periodic axes, each way counts as a separate contact. The condition holds in every roomy container, by which we mean that every side is longer than 2Nr. For hard walls our starting point is the theorem of Simányi (1999) for two balls of equal mass. A wall reverses one velocity coordinate, which destroys a conserved momentum but adds no dispersing curvature. We unfold the walls and follow the induction that Simányi and his collaborators developed for periodic containers. New ingredients are a signed-graph criterion for the sets of collisions that couple all degrees of freedom; finite Fourier tests for collision avoidance in the presence of center-of-mass drift; a proof that a singular flow-out cannot coincide with a set of exceptional neutral rank, for collision words that start in the first free flight after the singularity, by varying the impact times at fixed endpoint velocities; a divergence estimate that controls visits from the singular sections; and a recurrence argument with a fixed time step that excludes a hypersurface separating two ergodic components.

## Contents

- `paper/ergodicity_hard_balls_rectangular_boxes_v1.pdf`: the paper (v1, 45 pages).
- `paper/ergodicity_hard_balls_rectangular_boxes_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 08:40:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981670** (`2026-12-26 09:32:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
