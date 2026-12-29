# Boltzmann's Ergodic Hypothesis Holds for Equal-Sized Hard Balls in Any Roomy Rectangular Box

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/QVVQK.VCQJS  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25735686  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25651130  
**Hexagon Math:** https://hexagonmath.org/2612.08820

## Abstract

We prove that equal-sized hard balls, with arbitrary masses, form an ergodic system in every roomy rectangular box. For balls on a torus this is the Boltzmann–Sinai hypothesis, whose proof Simányi completed in 2013. For a rectangular box with hard walls only two balls had been treated (Simányi, 1999), and Szász (2008) listed hard balls in a box as an open problem. Our theorem holds for any number N ≥ 2 of balls of radius r in every dimension at least two, and each axis of the box either ends at two hard walls or is periodic. Roomy means that every side is longer than 2Nr, so that the balls fit in a row with space to spare. At fixed positive energy, with zero total momentum along the periodic axes and with common translations along these axes factored out, the flow is ergodic, completely hyperbolic, K-mixing and Bernoulli. The same conclusions hold in narrower boxes under a weaker geometric condition.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hard_balls_rectangular_boxes/tree/main/lean (eight Lean statements compared with `lake comparator` and checked by `nanoda 0.4.32`). Given nine published theorems, the formalization proves complete hyperbolicity, ergodicity, the K-property and the Bernoulli property under the geometric hypothesis (H) of Theorem 1.2. It also proves this conclusion when every side is longer than 2Nr, by proving (H) in that case. The published theorems are explicit inputs. Their proofs remain outside Lean. Of ten numbered results, five use such inputs and five do not. For Theorem 4.4 Lean proves that some finite family of resonances suffices. For Theorem 5.2 it assumes a regular segment for the whole system. See the [results, hypotheses and limits](lean/README.md) and the [guide](lean/WHAT_TO_READ.md).

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_balls_rectangular_boxes/

## Contents

- `paper/ergodicity_hard_balls_rectangular_boxes_v3.pdf`: the paper (v3, 58 pages).
- `paper/ergodicity_hard_balls_rectangular_boxes_v3.tex`: its LaTeX source.
- `paper/figures/fig1_containers.pdf, paper/figures/fig2_plane.pdf, paper/figures/fig3_unfolding.pdf, paper/figures/fig4_signed_graph.pdf, paper/figures/fig5_flowout.pdf, paper/figures/fig6_layer.pdf`: the figures.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_balls_rectangular_boxes/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_balls_rectangular_boxes/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 02:25:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982091** (`2026-12-29 02:40:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
