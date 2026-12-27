-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Strain

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Vortex.RigidBody

open CurlTests

theorem rigid_deriv (V Ω o x : X) :
    HasFDerivAt (rigidVelocity V Ω o) (crossB Ω) x :=
  (linear_deriv Ω o x).const_add V

/-- The derivative of a rigid velocity is skew-symmetric. -/
theorem rigid_deriv_skew (V Ω o x : X) (i j : Axis) :
    Strain.derivEntry (rigidVelocity V Ω o) i j x +
      Strain.derivEntry (rigidVelocity V Ω o) j i x = 0 := by
  unfold Strain.derivEntry
  rw [(rigid_deriv V Ω o x).fderiv]
  have h (v : X) : ⟪v, crossB Ω v⟫_ℝ = 0 := Swirl.inner_V_self Ω v
  have hs := h (unitVec j + unitVec i)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    h, h, zero_add, add_zero] at hs
  simpa [unitVec, EuclideanSpace.inner_single_left] using hs

variable {B : Set X} {G : Strain.DerivTensor} {V Ω o : X}

private theorem integral_compl_of_zero (hB : MeasurableSet B) {f : X → ℝ}
    (hf : ∀ᵐ x ∂volume, x ∈ B → f x = 0) :
    (∫ x in Bᶜ, f x) = ∫ x, f x := by
  rw [← integral_indicator hB.compl]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  by_cases h : x ∈ B
  · simp [h, hx h]
  · simp [h]

/-- At terminal rest the body contributes no kinetic energy. -/
theorem fluidEnergy_eq_kinetic (ρ : ℝ) {u : Flow} (hB : MeasurableSet B)
    (hu : agrees B u 0) :
    fluidEnergy ρ B u = kinetic ρ u := by
  rw [fluidEnergy, kinetic, sq_integral]
  apply congrArg (fun r : ℝ => ρ / 2 * r)
  apply integral_compl_of_zero hB
  filter_upwards [hu] with x hx h
  simp [hx h]

theorem symPart_zero_on_body (hG : RigidGradientOn B G V Ω o) (i j : Axis) :
    ∀ᵐ x ∂volume, x ∈ B → Strain.symPart G i j x = 0 := by
  unfold Strain.symPart
  filter_upwards [hG, Lp.coeFn_smul (1 / 2 : ℝ) (G i j + G j i),
    Lp.coeFn_add (G i j) (G j i)] with x hx hs ha h
  rw [hs, Pi.smul_apply, ha, Pi.add_apply, hx h i j, hx h j i,
    rigid_deriv_skew, smul_zero]

/-- Rigid motion contributes no strain dissipation, even during rotation. -/
theorem fluidStrain_eq_strainCost (μ : ℝ) (hB : MeasurableSet B)
    (hG : RigidGradientOn B G V Ω o) :
    fluidStrain μ B G = Strain.strainCost μ G := by
  unfold fluidStrain Strain.strainCost
  apply congrArg (fun r : ℝ => 2 * μ * r)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, ← pow_two]
  apply integral_compl_of_zero hB
  filter_upwards [symPart_zero_on_body hG i j] with x hx h
  simp [hx h]

/-- Fluid dissipation equals viscosity times the extended enstrophy. -/
theorem fluidStrain_eq_dissipation (μ : ℝ) {w : Flow} (hB : MeasurableSet B)
    (hG : RigidGradientOn B G V Ω o) (h : Strain.Approximable w G) :
    fluidStrain μ B G = dissipation μ w :=
  (fluidStrain_eq_strainCost μ hB hG).trans (Strain.strainCost_eq_dissipation μ h)

end Vortex.RigidBody
end
