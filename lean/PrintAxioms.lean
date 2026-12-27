-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

import Vortex

#check @Vortex.Cutoff.energy
#print axioms Vortex.Cutoff.energy
#check @Vortex.Cutoff.covariance
#print axioms Vortex.Cutoff.covariance
#check @Vortex.Cutoff.nonzero_field
#print axioms Vortex.Cutoff.nonzero_field
#check @Vortex.Cutoff.cutoff_independent
#print axioms Vortex.Cutoff.cutoff_independent
#check @Vortex.GlobalShift.impulse_shift
#print axioms Vortex.GlobalShift.impulse_shift
#check @Vortex.Region.neumann_existsUnique
#print axioms Vortex.Region.neumann_existsUnique
#check @Vortex.Region.PotentialOn.unique
#print axioms Vortex.Region.PotentialOn.unique
#check @Vortex.Rigid.interior_curl
#print axioms Vortex.Rigid.interior_curl
#check @Vortex.unit_witnesses
#print axioms Vortex.unit_witnesses
#check @Vortex.Cutoff.sphere_mass
#print axioms Vortex.Cutoff.sphere_mass
#check @Vortex.Cutoff.sphere_energy
#print axioms Vortex.Cutoff.sphere_energy
#check @Vortex.Disk.axial_sheet
#print axioms Vortex.Disk.axial_sheet
#check @Vortex.Cutoff.sphere_body
#print axioms Vortex.Cutoff.sphere_body
#check @Vortex.Cutoff.sphere_added
#print axioms Vortex.Cutoff.sphere_added
#check @Vortex.Cutoff.ball_sheet
#print axioms Vortex.Cutoff.ball_sheet
#check @Vortex.SwirlProfile.HillData.translation_energy
#print axioms Vortex.SwirlProfile.HillData.translation_energy
#check @Vortex.Disk.translating_sheet
#print axioms Vortex.Disk.translating_sheet
#check @Vortex.Region.linked_basis
#print axioms Vortex.Region.linked_basis
#check @Vortex.Cutoff.linked_energy
#print axioms Vortex.Cutoff.linked_energy
#check @Vortex.Cutoff.neumann_any
#print axioms Vortex.Cutoff.neumann_any
#check @Vortex.GlobalShift.coupling_shift
#print axioms Vortex.GlobalShift.coupling_shift
#check @Vortex.Region.origin_terms
#print axioms Vortex.Region.origin_terms
#check @Vortex.Rebase.theorem_two_terms
#print axioms Vortex.Rebase.theorem_two_terms
#check @Vortex.Rebase.integral_basis
#print axioms Vortex.Rebase.integral_basis
#check @Vortex.Cutoff.free_circulation
#print axioms Vortex.Cutoff.free_circulation
#check @Vortex.Region.chain_basis
#print axioms Vortex.Region.chain_basis
#check @Vortex.Cutoff.chain_minimum
#print axioms Vortex.Cutoff.chain_minimum
#check @Vortex.Torus.axial_bound
#print axioms Vortex.Torus.axial_bound
#check @Vortex.Torus.matched
#print axioms Vortex.Torus.matched
#check @Vortex.thin_remainder
#print axioms Vortex.thin_remainder
#check @Vortex.TorusGeometry.axial_mass_lower
#print axioms Vortex.TorusGeometry.axial_mass_lower
#check @Vortex.Torus.thin_torus
#print axioms Vortex.Torus.thin_torus
#check @Vortex.exists_impulse_residual_gt
#print axioms Vortex.exists_impulse_residual_gt
#check @Vortex.UniformRing.axial_impulse
#print axioms Vortex.UniformRing.axial_impulse
#check @Vortex.UniformRing.impulse_mismatch
#print axioms Vortex.UniformRing.impulse_mismatch
#check @Vortex.Cutoff.stokes_zhukovskii
#print axioms Vortex.Cutoff.stokes_zhukovskii
#check @Vortex.Cutoff.inertia_shift
#print axioms Vortex.Cutoff.inertia_shift
#check @Vortex.Cutoff.additivity
#print axioms Vortex.Cutoff.additivity
#check @Vortex.Cutoff.inertia_monotone
#print axioms Vortex.Cutoff.inertia_monotone
#check @Vortex.Cutoff.rigid_comparison
#print axioms Vortex.Cutoff.rigid_comparison
#check @Vortex.Cutoff.axisymmetry
#print axioms Vortex.Cutoff.axisymmetry
#check @Vortex.Work.support_free
#print axioms Vortex.Work.support_free
#check @Vortex.TimeBound.confined_stroke
#print axioms Vortex.TimeBound.confined_stroke
#check @Vortex.HasVorticity.mem_inside_of_admissible
#print axioms Vortex.HasVorticity.mem_inside_of_admissible
#check @Vortex.Strain.strainCost_eq_dissipation
#print axioms Vortex.Strain.strainCost_eq_dissipation
#check @Vortex.Region.local_exact
#print axioms Vortex.Region.local_exact
#check @Vortex.Cutoff.least_dissipation
#print axioms Vortex.Cutoff.least_dissipation
#check @Vortex.Cutoff.inertia_subtraction
#print axioms Vortex.Cutoff.inertia_subtraction
#check @Vortex.RigidBody.fluidStrain_eq_dissipation
#print axioms Vortex.RigidBody.fluidStrain_eq_dissipation
#check @Vortex.RigidBody.fluidEnergy_eq_kinetic
#print axioms Vortex.RigidBody.fluidEnergy_eq_kinetic
#check @Vortex.Work.wake_measurable
#print axioms Vortex.Work.wake_measurable
#check @Vortex.RigidBody.support_free
#print axioms Vortex.RigidBody.support_free
#check @Vortex.RigidBody.confined_work
#print axioms Vortex.RigidBody.confined_work
#check @Vortex.Strain.VelocityGradient.strainCost_eq_dissipation
#print axioms Vortex.Strain.VelocityGradient.strainCost_eq_dissipation
#check @Vortex.Cutoff.linear_vorticity
#print axioms Vortex.Cutoff.linear_vorticity
#check @Vortex.Cutoff.hill
#print axioms Vortex.Cutoff.hill
#check @Vortex.TorusGeometry.velocity
#print axioms Vortex.TorusGeometry.velocity
#check @Vortex.Ellipsoid.aligned_minimum
#print axioms Vortex.Ellipsoid.aligned_minimum
#check @Vortex.Ellipsoid.comparison
#print axioms Vortex.Ellipsoid.comparison
#check @Vortex.Cutoff.hill_minimum
#print axioms Vortex.Cutoff.hill_minimum
#check @Vortex.Cutoff.hill_strain
#print axioms Vortex.Cutoff.hill_strain
#check @Vortex.Ball.rotation_sol
#print axioms Vortex.Ball.rotation_sol
#check @Vortex.Cutoff.hill_vorticity
#print axioms Vortex.Cutoff.hill_vorticity
#check @Vortex.Cutoff.sharp_strain
#print axioms Vortex.Cutoff.sharp_strain
#check @Vortex.Cutoff.coupled_law
#print axioms Vortex.Cutoff.coupled_law
#check @Vortex.Cutoff.coupled_shift
#print axioms Vortex.Cutoff.coupled_shift
#check @Vortex.Cutoff.ball_gram
#print axioms Vortex.Cutoff.ball_gram
#check @Vortex.SwirlProfile.optimizer
#print axioms Vortex.SwirlProfile.optimizer
#check @Vortex.schur_penalty
#print axioms Vortex.schur_penalty
#check @Vortex.Cutoff.joint
#print axioms Vortex.Cutoff.joint
#check @Vortex.Helicity.coupled_vs_linear
#print axioms Vortex.Helicity.coupled_vs_linear
#check @Vortex.Cutoff.least_coupled
#print axioms Vortex.Cutoff.least_coupled
#check @Vortex.ClassicalHill.data
#print axioms Vortex.ClassicalHill.data
#check @Vortex.Cutoff.swirling_minimum
#print axioms Vortex.Cutoff.swirling_minimum
#check @Vortex.Cutoff.virtual_schur
#print axioms Vortex.Cutoff.virtual_schur
#check @Vortex.Cutoff.joint_coupled
#print axioms Vortex.Cutoff.joint_coupled
#check @Vortex.Cutoff.ball_joint_strict
#print axioms Vortex.Cutoff.ball_joint_strict
#check @Vortex.Cutoff.joint_circulation
#print axioms Vortex.Cutoff.joint_circulation
#check @Vortex.Cutoff.joint_free_circulation
#print axioms Vortex.Cutoff.joint_free_circulation
#check @Vortex.Cutoff.joint_vorticity
#print axioms Vortex.Cutoff.joint_vorticity
#check @Vortex.Region.ball_green
#print axioms Vortex.Region.ball_green
#check @Vortex.Wake.sharp_interpolation
#print axioms Vortex.Wake.sharp_interpolation
#check @Vortex.Wake.sharpness
#print axioms Vortex.Wake.sharpness
#check @Vortex.Wake.realizes_profile
#print axioms Vortex.Wake.realizes_profile
#check @Vortex.RateEq.rate_eq
#print axioms Vortex.RateEq.rate_eq
#check @Vortex.RateEq.sharpness_smooth
#print axioms Vortex.RateEq.sharpness_smooth
#check @Vortex.Wake.weighted_measure
#print axioms Vortex.Wake.weighted_measure
#check @Vortex.Wake.truncated_law
#print axioms Vortex.Wake.truncated_law
#check @Vortex.SheetAttainment.sharp
#print axioms Vortex.SheetAttainment.sharp
#check @Vortex.Wake.rate
#print axioms Vortex.Wake.rate
#check @Vortex.Cutoff.two_balls
#print axioms Vortex.Cutoff.two_balls
#check @Vortex.Cutoff.two_balls_rigid_eigenvalues
#print axioms Vortex.Cutoff.two_balls_rigid_eigenvalues
#check @Vortex.Partition.minimum
#print axioms Vortex.Partition.minimum
#check @Vortex.Partition.comparison
#print axioms Vortex.Partition.comparison
#check @Vortex.Cutoff.added_translation_pos
#print axioms Vortex.Cutoff.added_translation_pos
#check @Vortex.RigidBody.positive_body
#print axioms Vortex.RigidBody.positive_body
#check @Vortex.RigidBody.ball_body
#print axioms Vortex.RigidBody.ball_body
#check @Vortex.Gaussian.fraction
#print axioms Vortex.Gaussian.fraction
#check @Vortex.Gaussian.truncated_energy_fraction
#print axioms Vortex.Gaussian.truncated_energy_fraction
#check @Vortex.Gaussian.existsUnique_stationary
#print axioms Vortex.Gaussian.existsUnique_stationary
#check @Vortex.Gaussian.captured_lt_of_stationary
#print axioms Vortex.Gaussian.captured_lt_of_stationary
#check @Vortex.Gaussian.peak_value
#print axioms Vortex.Gaussian.peak_value
#check @Vortex.Gaussian.gaussian_integral
#print axioms Vortex.Gaussian.gaussian_integral
#check @Vortex.Gaussian.truncated_impulse
#print axioms Vortex.Gaussian.truncated_impulse
#check @Vortex.Gaussian.energy_share
#print axioms Vortex.Gaussian.energy_share
#check @Vortex.Strain.Homogeneous.curl_properties
#print axioms Vortex.Strain.Homogeneous.curl_properties
#check @Vortex.Cutoff.homogeneous_floor
#print axioms Vortex.Cutoff.homogeneous_floor
#check @Vortex.Cutoff.homogeneous_hill
#print axioms Vortex.Cutoff.homogeneous_hill
#check @Vortex.TorusGeometry.inertia_zz
#print axioms Vortex.TorusGeometry.inertia_zz
#check @Vortex.TorusGeometry.minimum
#print axioms Vortex.TorusGeometry.minimum
#check @Vortex.Axial.Ellipsoid.bound_eq_gain_mul
#print axioms Vortex.Axial.Ellipsoid.bound_eq_gain_mul
