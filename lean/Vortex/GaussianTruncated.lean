-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Truncated

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace Vortex.Gaussian

def radialJ (x : ℝ) := ∫ r in (0:ℝ)..x, r^2 * Real.exp (-r^2/2)

private theorem gaussian_deriv (r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t^2/2)) (-(r * Real.exp (-r^2/2))) r := by
  convert ((hasDerivAt_pow 2 r).neg.div_const 2).exp using 1; norm_num; ring

private theorem gaussian_tail {x : ℝ} (hx : 0 ≤ x) :
    (∫ r in Set.Ioi x, r * Real.exp (-r^2/2)) = Real.exp (-x^2/2) := by
  let f := fun r : ℝ => Real.exp (-r^2/2)
  have ha : StrictAntiOn f (Set.Ici x) := by
    intro a ha b hb hab
    apply Real.exp_lt_exp.mpr
    linarith [(sq_lt_sq₀ (hx.trans ha) (hx.trans hb)).mpr hab]
  have himg : f '' Set.Ioi x = Set.Ioo 0 (f x) := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      change x < r at hr
      exact ⟨Real.exp_pos (-r^2/2), ha le_rfl hr.le hr⟩
    · rintro ⟨hy, hyx⟩
      have hl : Real.log y < -x^2/2 := (Real.log_lt_iff_lt_exp hy).mpr hyx
      have hs := Real.sq_sqrt (show 0 ≤ -2 * Real.log y by nlinarith [sq_nonneg x])
      have hr : x < √(-2 * Real.log y) :=
        (sq_lt_sq₀ hx (Real.sqrt_nonneg (-2 * Real.log y))).mp (by linarith)
      have he : -(√(-2 * Real.log y))^2/2 = Real.log y := by linarith
      exact ⟨√(-2 * Real.log y), hr, by simp only [f, he, Real.exp_log hy]⟩
  have h := integral_image_eq_integral_abs_deriv_smul
    (f := f) (f' := fun r => -(r * f r)) measurableSet_Ioi
    (fun r _ => (gaussian_deriv r).hasDerivWithinAt)
    (ha.injOn.mono Set.Ioi_subset_Ici_self) (fun _ => (1 : ℝ))
  have hf : 0 ≤ f x := (Real.exp_pos (-x^2/2)).le
  rw [himg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hf,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  change (∫ r in Set.Ioi x, r * f r) = f x
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hp : 0 < r * f r := mul_pos (lt_of_le_of_lt hx hr) (Real.exp_pos (-r^2/2))
  simp only [abs_neg, abs_of_pos hp, smul_eq_mul, mul_one]

/-- The exterior Gaussian integral cancels the boundary term at the cutoff. -/
theorem radial_identity {x : ℝ} (hx : 0 ≤ x) :
    (∫ r in (0:ℝ)..x, r^4 * Real.exp (-r^2/2)) +
      x^3 * (∫ r in Set.Ioi x, r * Real.exp (-r^2/2)) = 3 * radialJ x := by
  have hd (r : ℝ) : HasDerivAt (fun t : ℝ => t^3 * Real.exp (-t^2/2))
      (3 * (r^2 * Real.exp (-r^2/2)) - r^4 * Real.exp (-r^2/2)) r := by
    convert (hasDerivAt_pow 3 r).mul (gaussian_deriv r) using 1; norm_num; ring
  rw [gaussian_tail hx, radialJ, add_comm, ← eq_sub_iff_add_eq,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)]
  · simp
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

/-- Fraction of the Fourier kinetic energy given by the truncated impulse
bound at radius `R = σ * x`, assuming the radial reduction about `o`. -/
theorem truncated_energy_fraction {ρ σ c x : ℝ} {o e : X}
    {m : MeasureCurl.Polar} {u : Flow}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hc : c ≠ 0) (hx : 0 < x) (he : ‖e‖ = 1)
    (hI : Truncated.eff ρ (σ*x) o m =
      (4*π/3 * ρ * c * σ^5 *
        ((∫ r in (0:ℝ)..x, r^4 * Real.exp (-r^2/2)) +
          x^3 * (∫ r in Set.Ioi x, r * Real.exp (-r^2/2)))) • e)
    (hE : kinetic ρ u = π^(3/2 : ℝ) / 3 * ρ * c^2 * σ^7) :
    ‖Truncated.eff ρ (σ*x) o m‖^2 / (4*π*ρ*(σ*x)^3) / kinetic ρ u =
      12 / √π * (radialJ x)^2 / x^3 := by
  have hπ : π^(3/2 : ℝ) = π * √π := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hI, radial_identity hx.le, norm_smul, he, mul_one, Real.norm_eq_abs,
    sq_abs, hE, hπ]
  field_simp [hc, Real.pi_ne_zero]
  ring

end Vortex.Gaussian
end
