# Hill's Spherical Vortex Dissipates Less Energy Than Any Rival of Equal Impulse in the Same Ball

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/SDCPC.NZFMM  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25660632  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25660631

## Abstract

How little kinetic energy can a flow in unbounded three-dimensional space have when its hydrodynamic impulse is given, and how little viscous dissipation? We answer both questions exactly for divergence-free velocity fields whose vorticity lies in a prescribed bounded Lipschitz set Ω. When the exterior of Ω is connected and simply connected, the least energy is a quadratic form in the linear and angular impulse, and its matrix is half the inverse of the classical virtual-mass tensor of a rigid body of shape Ω. For tori, knotted tubes and links we find the least energy at given impulse and circulations: the circulations add an inductance term and shift the impulse. The least dissipation at given linear impulse is governed in the same way by the difference between the inertia tensors of a frozen and of an ideal liquid that fills a cavity of shape Ω. On a ball the unique minimizer of the dissipation is Hill's spherical vortex; this extends a theorem of Parker on electric currents. When the angular impulse is prescribed as well, the unique minimizer on a ball is an explicit swirling Hill vortex. For unforced viscous flows, whose vorticity does not stay in a bounded set, two further sharp inequalities replace the support condition by a moment of the vorticity or by a cutoff of the impulse. All these bounds are kinematic: they hold at each instant, without symmetry or steadiness. Together with the energy balance they give lower bounds for the work that sets a viscous fluid in motion. In fourteen three-dimensional Navier-Stokes simulations the two inequalities for spreading vorticity hold in all saved states, and the explicit minimizers reach the least dissipation up to the error of the grid.

## Contents

- `paper/least_energy_and_dissipation_at_given_impulse_v1.pdf`: the paper (v1, 22 pages).
- `paper/least_energy_and_dissipation_at_given_impulse_v1.tex`: its LaTeX source.
- `paper/fig1_bounds_and_simulations.pdf, paper/fig2_torus_and_ellipsoid.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:00:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981703** (`2026-12-26 16:21:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
