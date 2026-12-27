<!-- LIVE-LINKS-START -->
**Lean 4 checked the library. Comparator matched 21 selected Lean statements to their proofs, and nanoda checked those proofs.**

The sharp dissipation inequality on a ball, its equality criterion in terms of vorticity and the global moment inequality are proved without external theorems. The velocity constructions and other results use explicit inputs, including Biot–Savart inversion and exterior potential theory, that are not formalized in Lean.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Elaboration of the proofs against their stated hypotheses | Passed |
| nanoda | Independent checking of exported proof terms | Passed |
| Comparator | Agreement of the 21 selected statements with their solutions | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_least_energy_and_dissipation_at_given_impulse/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Hill's Spherical Vortex Dissipates Less Energy Than Any Rival of Equal Impulse in the Same Ball

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_least_energy_and_dissipation_at_given_impulse).

Fix a nonzero linear impulse and confine the vorticity to a ball of radius R. A translating sheet minimizes energy when the angular impulse about the center is zero. Hill's vortex minimizes viscous dissipation. Its rate is 15μ times the squared linear impulse divided by 2πρ²R⁵. For zero linear impulse, the zero field attains both minima when angular impulse is also zero.

## Results and assumptions

The spatial domain is three-dimensional Euclidean space. A region D is nonempty, open and bounded. Confined velocity impulses use a smooth compactly supported cutoff equal to one on a neighborhood of the closure of D. The fluid density ρ, dynamic viscosity μ in viscous statements, radii and length scales are positive. Equality of L² fields means equality almost everywhere. Enstrophy is the integral of squared vorticity. Its moment of order 2p weights this integrand by distance from the chosen center raised to the power 2p. For ordinary vorticity with an absolutely convergent first moment, the linear impulse is (ρ/2) times the integral of (x − o) × ω(x).

[SharpBall](Vortex/SharpBall.lean) proves the exact ball dissipation inequality in vorticity and in strain, with equality characterized by the curl. [Witnesses](Vortex/Witnesses.lean) constructs nonzero examples. The [claim map](CLAIM_MAP.tsv) identifies the 21 comparison targets and the other library results. The [guide](WHAT_TO_READ.md) explains the proofs and analytic inputs. The [kernel audit](AUDIT.md) records logical dependencies. There are zero custom Lean axioms. The exterior Hodge and Sobolev results, Biot–Savart inversion and other external results listed below are explicit inputs. They are not formalized in Lean. The [source list](formalization.yaml) gives the references and their roles. Each theorem's hypotheses apply to its entire conclusion. Some parts also have separate proofs with fewer inputs.

### Theorem 1 and Corollary 1

The six-component energy minimum has a unique velocity with a rigid interior. Lean proves weak Neumann matching, the change of origin and domain monotonicity. The hypotheses are exterior potential representation, gradient density and a boundary of zero volume. Uniqueness of the normalized exterior scalar uses connectedness.

For a ball, the calculation of total mass uses compact and scalar approximation and a Green identity proved in [GreenBall](Vortex/GreenBall.lean). Ordinary Hill energy equals 10/7 times the zero-angular-impulse ball floor. This identity includes zero linear impulse.

For a disk, the proof uses the classical limiting axial mass of oblate spheroids and absence of periods on each spheroid. Exterior exactness and density imply that condition. Lean builds the optimizer as a strong limit. Identification with the classical translating field and its potential jump uses the unit-speed solution, its traces, decay, normal velocity and the two-face Green formula.

### Theorem 2 and Corollary 2

Lean constructs the normalized harmonic basis and proves the energy minimum at prescribed periods, its equality case, invariances and the free-circulation formula. It uses exterior potential representation, gradient density, Weyl regularity, whole-space gradient representation and a linear period map satisfying de Rham exactness. The exterior loops are closed and C¹. The proof uses L² extensions of C¹ curl-free exterior wire fields whose finite integer combinations have the identity matrix of circulations on these loops.

For a family of circular tori the proof uses the inductance expansion and an impulse mismatch estimate, with the axial mass bounded below by displaced mass. For constant azimuthal vorticity the mismatch follows from the harmonic impulse expansion and a toroidal change of variables.

### Theorem 3 and Corollary 3

For confined solenoidal vorticity Lean proves positivity of effective inertia, the sharp minimum and uniqueness. The comparison with rigid inertia uses orthogonal projection. Identification of the subtracted tensor uses interior Neumann solutions with gradient approximation. Common-axis symmetry uses a regular open union of disjoint regions and rotation calculus as detailed in the guide.

The rate is viscosity times the integral of squared vorticity. Lean proves the corresponding strain identity for limits of smooth compact solenoidal fields. [Homogeneous](Vortex/Homogeneous.lean) proves the strain bound and the curl equality criterion on the homogeneous solenoidal completion used in the paper. Only gradient convergence is needed. The compared statement `Cutoff.sharp_strain` treats a velocity and gradient approximated together in L², a more restrictive formulation. Both have a confined curl and require no outside theorem. Constructing the minimizing velocity and identifying its gradient uses confined Biot–Savart inversion, compact and scalar approximation and solenoidal Sobolev density. The circular torus and ellipsoid calculations use both a Green identity and a change of variables. The ellipsoid gain is a quotient only for nonzero axial impulse. Its multiplicative form includes zero.

The stroke estimates use nonnegative duration, the fluid energy inequality and an integrable fluid rate. Body sets are measurable, with terminal rest. Almost everywhere in time the extended gradient and curl are L² limits of those of smooth compact solenoidal fields, with rigid gradient in the body. Lean derives the rate and terminal energy identities. Terminal velocity and the time path are separate data.

- The confined estimate uses inversion, a weak curl supported in the closed region and a null frontier almost everywhere in time, measurable cost and terminal support with exterior exactness and density.
- The support-free estimate uses compact and scalar approximation, a measurable L² vorticity path with finite moment of order 2p almost everywhere for real p > 5/2, and a solenoidal terminal velocity with the curl-measure condition of Theorem 5.

### Theorem 4

The six-moment vorticity minimum and change of origin do not need inversion. Given compact and scalar approximation and the proved ball Green identity, Lean constructs the ordinary Hill velocity. The combined statement `Cutoff.swirling_minimum` assumes the ball Green identity, compact and scalar approximation and confined Biot–Savart inversion throughout. It adds the compact swirl, proves uniqueness and computes the combined energy and helicity. The velocity has a globally Lipschitz representative. The library proves the Schur penalty and the joint helicity and impulse estimates in the corresponding period settings.

### Theorem 5

For real p > 5/2 and L² vorticity of finite moment of order 2p, Lean proves absolute convergence, the sharp inequality, equality classification and the limiting constant. It constructs nonzero solenoidal extremizers for any unit direction, center, positive scale and nonzero amplitude. Velocity realization uses whole-space inversion for finite absolute first moment.

For the truncated impulse the velocity is solenoidal and square-integrable. The distributional curl is represented by a locally finite positive measure and a measurable direction of unit norm almost everywhere. The measure must have finite weighted variation. The weighted variation is the integral of (1 + distance to the chosen center)⁻² against that measure. The volume identity, energy floor and equality criterion use compact and scalar approximation. The separate sheet attainment result also uses a surface measure and the Stokes jump identity.

## Examples and limits of the verification

The effective tensor is additive for finite families with pairwise disjoint closures. For two equal balls with disjoint closures, the tensor is independent of separation. The optimal partition of impulse uses a nonempty finite family of positive definite component tensors. For a measurable body at rest inside the confining region, the proof gives the improved terminal bound and proves strict improvement for positive volume and nonzero linear impulse.

For a nonzero Gaussian dipole with both tests centered at its origin, Lean derives the moment fraction and, given the classical Fourier energy, the energy fraction and its unique optimal radius. A [separate rational calculation](scripts/gaussian.py) checks the five rounded values in Remark 3.

The numerical simulations, the empirical comparisons in Section 6 and the open questions are outside the proof. The stroke inequalities do not construct a Navier–Stokes evolution or assert dynamical attainment.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, Bash and Python 3. Run the following commands from this folder. Lake uses the versions in `lean-toolchain` and `lake-manifest.json`.

```sh
./scripts/check.sh
lake comparator
```

The script checks source files and statement hashes, builds the proof library and compares the axiom reports with the audit. Its final line is `PASS mapped declarations and kernel dependencies`. Comparator checks the statements listed in [comparator.json](comparator.json). The open goals in [RegistryChallenge.lean](RegistryChallenge.lean) are intentional. The solution imports the proof library independently.

Copyright (C) Dave Goel 2026–now. All rights reserved for the original material. See the [license](../LICENSE) and the [third-party notice](NOTICE).
