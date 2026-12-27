# Hill's Spherical Vortex Dissipates Less Energy Than Any Rival of Equal Impulse in the Same Ball

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/SDCPC.NZFMM  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25696674  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25660631

## Abstract

How little kinetic energy can a flow in unbounded three-dimensional space have when its hydrodynamic impulse is given, and how little viscous dissipation? We answer both questions exactly for divergence-free velocity fields whose vorticity lies in a prescribed bounded Lipschitz set Ω. When the exterior of Ω is connected and simply connected, the least energy is a quadratic form in the linear and angular impulse, and its matrix is half the inverse of the classical virtual-mass tensor of a rigid body of shape Ω. For tori, knotted tubes and links we find the least energy at given impulse and circulations: the circulations add an inductance term and shift the impulse. The least dissipation at given linear impulse is governed in the same way by the difference between the inertia tensors of a frozen and of an ideal liquid that fills a cavity of shape Ω. On a ball the unique minimizer of the dissipation is Hill's spherical vortex; this extends a theorem of Parker on electric currents. When the angular impulse is prescribed as well, the unique minimizer on a ball is an explicit swirling Hill vortex. For unforced viscous flows, whose vorticity does not stay in a bounded set, two further sharp inequalities replace the support condition by a moment of the vorticity or by a cutoff of the impulse. All these bounds are kinematic: they hold at each instant, without symmetry or steadiness. Together with the energy balance they give lower bounds for the work that sets a viscous fluid in motion. In fourteen three-dimensional Navier-Stokes simulations the two inequalities for spreading vorticity hold in all saved states, and the explicit minimizers reach the least dissipation up to the error of the grid.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_least_energy_and_dissipation_at_given_impulse/tree/main/lean

**Lean 4.37.1 formalization of Theorems 1–5 and Corollaries 1–3 of version 1 of the paper** (21 compared statements in `lean/RegistryChallenge.lean` proved in `lean/RegistrySolution.lean` with no extra Lean axioms: 9 proved without external theorems and 12 proved conditional on cited external analytic theorems — Amrouche–Bernardi–Dauge–Girault / Galdi / Cantarella–DeTurck–Gluck exterior Hodge and potential representation, Majda–Bertozzi Biot–Savart inversion, Evans Friedrichs/Sobolev approximation, and Temam Leray–Hopf energy balance — which are passed as explicit typed inputs and are not formalized in Lean; zero steps of this paper's own proof are assumed). For all 21 compared statements, `lake comparator` checked that the proofs match the stated Lean theorems and `nanoda` 0.4.32 checked the exported proofs. The numerical Navier–Stokes simulations, empirical comparisons in Section 6, and open questions are outside the formalization.

The [Lean README](lean/README.md) details all 21 compared statements, hypotheses, and omissions. The [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md) index the individual declarations.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_least_energy_and_dissipation_at_given_impulse/

## Contents

- `paper/least_energy_and_dissipation_at_given_impulse_v2.pdf`: the paper (v2, 22 pages).
- `paper/least_energy_and_dissipation_at_given_impulse_v2.tex`: its LaTeX source.
- `paper/fig1_bounds_and_simulations.pdf, paper/fig2_torus_and_ellipsoid.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 files and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see `LICENSE`).
- Third-party adapted material (`lean/Vortex/External/Reflection.lean`, adapted from QICLean by Sirui Lu): retains its original Apache License, Version 2.0, terms (see `lean/NOTICE` and `lean/licenses/QICLean.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_least_energy_and_dissipation_at_given_impulse/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_least_energy_and_dissipation_at_given_impulse/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (148 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 19:41:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981882** (`2026-12-27 19:51:26 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_least_energy_and_dissipation_at_given_impulse/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_least_energy_and_dissipation_at_given_impulse/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:00:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981703** (`2026-12-26 16:21:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_least_energy_and_dissipation_at_given_impulse/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_least_energy_and_dissipation_at_given_impulse/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 20:15:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981886** (`2026-12-27 20:39:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
