-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Minimum
public import Vortex.Kirchhoff
public import Vortex.ImpulseLaw
public import Vortex.RigidBody
public import Vortex.TimeBound
public import Vortex.BodyMass

@[expose] public section
noncomputable section

open MeasureTheory Matrix Filter
open scoped InnerProductSpace

namespace Vortex.RigidBody

variable {D : Region} {B : Set X} (η : Cutoff D) (o : X)

/-- Translational Kirchhoff fields restricted to the fluid and extended by zero. -/
def fluidTranslations (hB : MeasurableSet B) (i : Axis) : Flow :=
  let v := D.kirchhoff (η.tests o) (.inl i)
  ((Lp.memLp v).indicator hB.compl.nullMeasurableSet).toLp ((Bᶜ).indicator v)

theorem fluidTranslations_rep (hB : MeasurableSet B) (i : Axis) :
    ⇑(fluidTranslations η o hB i) =ᵐ[volume]
      (Bᶜ).indicator (D.kirchhoff (η.tests o) (.inl i)) :=
  ((Lp.memLp (D.kirchhoff (η.tests o) (.inl i))).indicator
    hB.compl.nullMeasurableSet).coeFn_toLp

/-- Restriction subtracts the displaced fluid mass from the translational block. -/
theorem fluidTranslations_tensor (hB : MeasurableSet B) (hBD : B ⊆ D.set) (ρ : ℝ) :
    tensor ρ (fluidTranslations η o hB) =
      tensor ρ (fun i : Axis => D.kirchhoff (η.tests o) (.inl i)) -
        (ρ * volume.real B) • (1 : Matrix Axis Axis ℝ) := by
  let v : Axis → Flow := fun i => D.kirchhoff (η.tests o) (.inl i)
  have hv (i : Axis) : agrees D.set (v i) (fun _ => unitVec i) :=
    D.lift_agrees (η.test_agrees o (.inl i))
  ext i j
  have hi : (∫ x in B, ⟪v i x, v j x⟫_ℝ) =
      ∫ _x in B, (1 : Matrix Axis Axis ℝ) i j := by
    apply integral_congr_ae
    apply (ae_restrict_iff' hB).mpr
    filter_upwards [hv i, hv j] with x h₁ h₂ hx
    rw [h₁ (hBD hx), h₂ (hBD hx)]
    simp [unit_inner, CurlTests.unit_coord, Matrix.one_apply, eq_comm]
  change ρ * ⟪fluidTranslations η o hB i, fluidTranslations η o hB j⟫_ℝ =
    ρ * ⟪v i, v j⟫_ℝ - (ρ * volume.real B) * (1 : Matrix Axis Axis ℝ) i j
  rw [Ball.cutoff_pair hB.compl (fluidTranslations_rep η o hB i)
    (fluidTranslations_rep η o hB j), L2.inner_def,
    ← integral_add_compl hB (L2.integrable_inner (𝕜 := ℝ) (v i) (v j)),
    hi, setIntegral_const, smul_eq_mul, mul_add, mul_assoc, add_sub_cancel_left]

/-- At terminal rest restriction preserves all three linear impulse moments. -/
theorem fluidTranslations_moments (hB : MeasurableSet B) (hex : D.NoPeriods)
    {u : Flow} (hu : u ∈ admissible D.set) (hrest : agrees B u 0) (ρ : ℝ) :
    moments ρ (fluidTranslations η o hB) u = η.impulse o ρ u ∘ Sum.inl := by
  have hp : u ∈ D.potential := ⟨hu.1, hex hu⟩
  rw [η.impulse_eq, ← D.impulse hp (η.tests o) ρ]
  funext i
  simp only [Function.comp_apply, moments, L2.inner_def]
  apply congrArg (ρ * ·)
  apply integral_congr_ae
  filter_upwards [fluidTranslations_rep η o hB i, hrest] with x hv hz
  by_cases hx : x ∈ B
  · simp [hz hx]
  · simp [hv, hx]

/-- Remark 2. The terminal fluid energy floor accounting for the body volume. -/
theorem body_bound {ρ : ℝ} {u : Flow} (hex : D.NoPeriods) (hρ : 0 < ρ)
    (hu : u ∈ admissible D.set) (hB : MeasurableSet B) (hBD : B ⊆ D.set)
    (hrest : agrees B u 0) :
    let M := tensor ρ (fun i : Axis => D.kirchhoff (η.tests o) (.inl i))
    let I : Axis → ℝ := η.impulse o ρ u ∘ Sum.inl
    let A := M - (ρ * volume.real B) • (1 : Matrix Axis Axis ℝ)
    A.PosDef → (I ⬝ᵥ (A⁻¹ *ᵥ I)) / 2 ≤ fluidEnergy ρ B u := by
  dsimp only
  rw [← fluidTranslations_tensor η o hB hBD ρ,
    fluidEnergy_eq_kinetic ρ hB hrest, kinetic, div_mul_eq_mul_div]
  intro hA
  exact div_le_div_of_nonneg_right
    (minimum hρ hA (fluidTranslations_moments η o hB hex hu hrest ρ)).1 (by norm_num)

end Vortex.RigidBody
end
