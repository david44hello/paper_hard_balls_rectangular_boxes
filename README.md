# Boltzmann's Ergodic Hypothesis Holds for Equal-Sized Hard Balls in Any Roomy Rectangular Box

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/QVVQK.VCQJS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25665141  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25651130

## Abstract

We prove ergodicity, under a geometric condition, for a gas of N ≥ 2 hard balls of equal radius r and arbitrary positive masses that move in a rectangular container of dimension ν ≥ 2 and collide elastically with each other and with the walls. Each axis of the container is either bounded by two hard walls or periodic, in any combination. We fix the energy, and on the periodic axes we also set the total momentum to zero and factor out common translations. The resulting flow is completely hyperbolic, ergodic, K-mixing and Bernoulli. The condition concerns every system obtained by keeping at least two of the balls and unfolding any subset of the wall axes into periodic ones, including the original system. Its configuration space must have nonempty connected interior, and at each boundary point the inward normals of all active contacts, with balls and with walls, must be positively independent, that is, no nontrivial nonnegative combination of them vanishes. When two balls touch in several ways around the periodic axes, each way counts as a separate contact. The condition holds in every roomy container, by which we mean that every side is longer than 2Nr. For hard walls our starting point is the theorem of Simányi (1999) for two balls of equal mass. A wall reverses one velocity coordinate, which destroys a conserved momentum but adds no dispersing curvature. We unfold the walls and follow the induction that Simányi and his collaborators developed for periodic containers. New ingredients are a signed-graph criterion for the sets of collisions that couple all degrees of freedom; finite Fourier tests for collision avoidance in the presence of center-of-mass drift; a proof that a singular flow-out cannot coincide with a set of exceptional neutral rank, for collision words that start in the first free flight after the singularity, by varying the impact times at fixed endpoint velocities; a divergence estimate that controls visits from the singular sections; and a recurrence argument with a fixed time step that excludes a hypersurface separating two ergodic components.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hard_balls_rectangular_boxes/tree/main/lean (eight Lean statements compared with `lake comparator` and checked by `nanoda 0.4.32`). Given nine published theorems, the formalization proves complete hyperbolicity, ergodicity, the K-property and the Bernoulli property under the geometric hypothesis (H) of Theorem 1.2. It also proves this conclusion when every side is longer than 2Nr, by proving (H) in that case. The published theorems are explicit inputs. Their proofs remain outside Lean. Of ten numbered results, five use such inputs and five do not. For Theorem 4.4 Lean proves that some finite family of resonances suffices. For Theorem 5.2 it assumes a regular segment for the whole system. See the [results, hypotheses and limits](lean/README.md) and the [guide](lean/WHAT_TO_READ.md).

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_balls_rectangular_boxes/

## Contents

- `paper/ergodicity_hard_balls_rectangular_boxes_v2.pdf`: the paper (v2, 45 pages).
- `paper/ergodicity_hard_balls_rectangular_boxes_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_balls_rectangular_boxes/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_balls_rectangular_boxes/blob/main/timestamps/v1.01/SHA256SUMS.txt) (208 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 17:47:05 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 17:47 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_balls_rectangular_boxes/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_balls_rectangular_boxes/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 08:40:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981670** (`2026-12-26 09:32:15 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_balls_rectangular_boxes/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_balls_rectangular_boxes/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 18:50:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981721** (`2026-12-26 19:09:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
