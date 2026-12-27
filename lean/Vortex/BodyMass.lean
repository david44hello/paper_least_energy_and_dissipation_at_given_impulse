-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.BallMass
public import Vortex.TorusGeometry

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter Metric
open scoped InnerProductSpace

namespace Vortex

theorem Region.core_rep {D : Region} {u : Flow} {f : X → X}
    (hu : agrees D.set u f) :
    ⇑(D.core u) =ᵐ[volume] D.set.indicator f := by
  have hz : agrees D.setᶜ (D.core u) 0 := D.core_confined u
  filter_upwards [D.core_agrees u, hu, hz] with x hc he h₀
  by_cases hx : x ∈ D.set
  · rw [Set.indicator_of_mem hx, hc hx, he hx]
  · rw [Set.indicator_of_notMem hx]
    exact h₀ hx

namespace Cutoff

variable {D : Region} (η : Cutoff D)

def bodyMass (o : X) (ρ : ℝ) : Matrix Six Six ℝ :=
  tensor ρ (fun i => D.core (D.kirchhoff (η.tests o) i))

def addedMass (o : X) (ρ : ℝ) : Matrix Six Six ℝ :=
  let k := D.kirchhoff (η.tests o)
  tensor ρ (fun i => k i - D.core (k i))

theorem virtual_sub_body (o : X) (ρ : ℝ) :
    η.virtual o ρ - η.bodyMass o ρ = η.addedMass o ρ := by
  apply sub_eq_iff_eq_add'.mpr
  exact D.body_plus_added ρ (D.kirchhoff (η.tests o))

theorem bodyMass_apply (o : X) (ρ : ℝ) (i j : Six) :
    η.bodyMass o ρ i j =
      ρ * ∫ x in D.set, ⟪Rigid.rigid o i x, Rigid.rigid o j x⟫_ℝ := by
  have h (k : Six) := Region.core_rep (D.lift_agrees (η.test_agrees o k))
  exact congrArg (ρ * ·) (Ball.cutoff_pair D.isOpen.measurableSet (h i) (h j))

private theorem basis_inner (i j : Axis) :
    ⟪unitVec i, unitVec j⟫_ℝ = (1 : Matrix Axis Axis ℝ) i j := by
  simp [unit_inner, CurlTests.unit_coord, Matrix.one_apply, eq_comm]

theorem body_translation (o : X) (ρ : ℝ) :
    (η.bodyMass o ρ).submatrix Sum.inl Sum.inl =
      (ρ * volume.real D.set) • (1 : Matrix Axis Axis ℝ) := by
  ext i j
  simp only [Matrix.submatrix_apply, bodyMass_apply, Rigid.rigid, Sum.elim_inl,
    setIntegral_const, basis_inner, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem virtual_ge_body (o : X) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (η.virtual o ρ - η.bodyMass o ρ).PosSemidef := by
  rw [η.virtual_sub_body]
  let k := D.kirchhoff (η.tests o)
  exact (posSemidef_gram ℝ (fun i => k i - D.core (k i))).smul hρ

/-- The translational virtual mass dominates the displaced fluid mass. -/
theorem translation_mass_lower (o : X) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((η.virtual o ρ).submatrix Sum.inl Sum.inl -
      (ρ * volume.real D.set) • (1 : Matrix Axis Axis ℝ)).PosSemidef := by
  rw [← η.body_translation o ρ]
  change ((η.virtual o ρ - η.bodyMass o ρ).submatrix Sum.inl Sum.inl).PosSemidef
  apply (η.virtual_ge_body o hρ).submatrix

theorem axial_mass_lower (o : X) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ * volume.real D.set ≤ η.virtual o ρ (.inl 2) (.inl 2) := by
  simpa [Matrix.one_apply, sub_nonneg] using
    (η.translation_mass_lower o hρ).diag_nonneg (i := 2)

open MeasureCurl

end Cutoff

namespace TorusGeometry

variable {R a ρ : ℝ}

theorem torus_volume (hc : ToroidalChange R a) :
    volume.real (torus R a) = 2 * π ^ 2 * R * a ^ 2 := by
  have hang (s : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * π), 2 * π * s * (R + s * cos θ)) =
        4 * π ^ 2 * R * s := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
    · simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        smul_eq_mul, circle_cos]
      ring
    all_goals
      apply Continuous.intervalIntegrable
      fun_prop
  have h := hc (fun _ => 1) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one, hang] at h
  rw [h, intervalIntegral.integral_const_mul, integral_id]
  ring

variable {D : Region} (η : Cutoff D) (o : X)

theorem translation_mass_lower (he : D.set = torus R a)
    (hc : ToroidalChange R a) (hρ : 0 ≤ ρ) :
    ((η.virtual o ρ).submatrix Sum.inl Sum.inl -
      (ρ * (2 * π ^ 2 * R * a ^ 2)) • (1 : Matrix Axis Axis ℝ)).PosSemidef := by
  simpa only [he, torus_volume hc] using η.translation_mass_lower o hρ

theorem axial_mass_lower (he : D.set = torus R a)
    (hc : ToroidalChange R a) (hρ : 0 ≤ ρ) :
    ρ * (2 * π ^ 2 * R * a ^ 2) ≤ η.virtual o ρ (.inl 2) (.inl 2) := by
  simpa only [he, torus_volume hc] using η.axial_mass_lower o hρ

end TorusGeometry

end Vortex
end
