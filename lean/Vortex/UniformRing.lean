-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.TorusGeometry
public import Vortex.TorusGap

@[expose] public section
noncomputable section

open MeasureTheory Real Filter Asymptotics
open scoped InnerProductSpace Topology

namespace Vortex.UniformRing

open TorusGeometry

/-- Uniform azimuthal vorticity, with the rotation field normalized to unit length. -/
def vorticity (R a Γ : ℝ) : X → X :=
  (torus R a).indicator fun x =>
    (Γ / (π * a ^ 2)) • ((perpRadius x)⁻¹ • rot 0 2 x)

def impulse (ρ R Γ a : ℝ) : ℝ :=
  ρ / 2 * ∫ x in torus R a, ⟪rot 0 2 x, vorticity R a Γ x⟫_ℝ

variable {R a : ℝ}

theorem integral_perpRadius (hc : ToroidalChange R a) :
    (∫ x in torus R a, perpRadius x) =
      2 * π ^ 2 * a ^ 2 * (R ^ 2 + a ^ 2 / 4) := by
  have hang (s : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * π),
        2 * π * s * (R + s * cos θ) * (R + s * cos θ)) =
        4 * π ^ 2 * R ^ 2 * s + 2 * π ^ 2 * s ^ 3 := by
    have he (θ : ℝ) :
        2 * π * s * (R + s * cos θ) * (R + s * cos θ) =
          2 * π * s * R ^ 2 + 4 * π * R * s ^ 2 * cos θ +
            2 * π * s ^ 3 * cos θ ^ 2 := by ring
    simp_rw [he]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
    · simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul, circle_cos, circle_cos_sq]
      ring
    all_goals
      apply Continuous.intervalIntegrable
      fun_prop
  rw [hc (fun t => t) continuous_id]
  simp_rw [hang]
  rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

theorem impulse_eq (ρ Γ : ℝ) (ha : 0 < a) (haR : a < R)
    (hc : ToroidalChange R a) :
    impulse ρ R Γ a = ρ * Γ * π * (R ^ 2 + a ^ 2 / 4) := by
  have ho : IsOpen (torus R a) := by
    unfold torus perpRadius
    apply isOpen_lt <;> fun_prop
  have hpair :
      (∫ x in torus R a, ⟪rot 0 2 x, vorticity R a Γ x⟫_ℝ) =
        ∫ x in torus R a, Γ / (π * a ^ 2) * perpRadius x := by
    apply setIntegral_congr_fun ho.measurableSet
    intro x hx
    have hx' : (perpRadius x - R) ^ 2 + x 2 ^ 2 < a ^ 2 := hx
    have hp := perpRadius_pos ha haR hx'.le
    simp only [vorticity, Set.indicator_of_mem hx, real_inner_smul_right,
      rotation_sq, sq (perpRadius x), ← mul_assoc (perpRadius x)⁻¹,
      inv_mul_cancel₀ hp.ne', one_mul]
  rw [impulse, hpair, integral_const_mul, integral_perpRadius hc]
  field_simp [ha.ne', Real.pi_pos.ne']

theorem axial_impulse {D : Region} {w : Flow} {Γ : ℝ} (ρ : ℝ)
    (hd : D.set = torus R a)
    (hw : ⇑w =ᵐ[volume.restrict D.set] vorticity R a Γ)
    (ha : 0 < a) (haR : a < R) (hc : ToroidalChange R a) :
    Axial.impulse D ρ w = ρ * Γ * π * (R ^ 2 + a ^ 2 / 4) := by
  rw [← impulse_eq ρ Γ ha haR hc, Axial.impulse, impulse, ← hd]
  apply congrArg (ρ / 2 * ·)
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx]

/-- The impulse hypothesis `hI` of `Vortex.thin_remainder`. -/
theorem impulse_mismatch {ρ : ℝ} {J : ℝ → ℝ} (Γ : ℝ) (hR : 0 < R)
    (hc : ∀ᶠ a in 𝓝[>] (0 : ℝ), ToroidalChange R a)
    (hJ : (fun a => J a - ρ * π * R ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun a => ρ * a ^ 2 * log (R / a))) :
    (fun a => impulse ρ R Γ a - Γ * J a) =O[𝓝[>] (0 : ℝ)]
      (fun a => ρ * Γ * a ^ 2 * log (R / a)) := by
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨c, hbound⟩ := isBigO_iff.mp hJ
  apply isBigO_iff.mpr
  use ‖π / 4‖ + c
  filter_upwards [self_mem_nhdsWithin, hid.eventually (Iio_mem_nhds hR),
    hid.eventually (Iio_mem_nhds (div_pos hR (Real.exp_pos 1))), hc, hbound]
    with a ha haR hsmall hca hj
  change 0 < a at ha
  change a < R at haR
  change a < R / exp 1 at hsmall
  have hl : 1 ≤ log (R / a) := by
    rw [← Real.exp_le_exp, Real.exp_log (div_pos hR ha), le_div_iff₀ ha, mul_comm]
    exact ((lt_div_iff₀ (Real.exp_pos 1)).mp hsmall).le
  have hs : ‖ρ * a ^ 2‖ ≤ ‖ρ * a ^ 2 * log (R / a)‖ := by
    rw [norm_mul (ρ * a ^ 2), Real.norm_of_nonneg (zero_le_one.trans hl)]
    exact le_mul_of_one_le_right (norm_nonneg (ρ * a ^ 2)) hl
  have he : impulse ρ R Γ a - Γ * J a =
      Γ * (π / 4 * (ρ * a ^ 2) - (J a - ρ * π * R ^ 2)) := by
    rw [impulse_eq ρ Γ ha haR hca]
    ring
  rw [he, show ρ * Γ * a ^ 2 * log (R / a) =
    Γ * (ρ * a ^ 2 * log (R / a)) by ring,
    norm_mul Γ, norm_mul Γ, mul_left_comm (‖π / 4‖ + c)]
  apply mul_le_mul_of_nonneg_left
  · apply le_trans (norm_sub_le (π / 4 * (ρ * a ^ 2)) (J a - ρ * π * R ^ 2))
    rw [norm_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (norm_nonneg (π / 4))) hj
  · exact norm_nonneg Γ

end Vortex.UniformRing
end
