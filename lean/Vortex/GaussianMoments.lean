-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Radial
public import Vortex.Global

@[expose] public section
noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace Vortex.Gaussian

/-- Gaussian dipole centered at the origin. -/
def f (c σ : ℝ) (e x : X) : X :=
  (c * Real.exp (-‖x‖^2 / (2 * σ^2))) • cross e x

/-- Classical one-dimensional Gaussian integral with arbitrary real power. -/
def GaussianIntegral : Prop :=
  ∀ a s : ℝ, 0 < a → 0 < s →
    (∫ r in Set.Ioi (0 : ℝ), r^(2*s-1) * Real.exp (-r^2 / a)) =
      a^s * Real.Gamma s / 2

theorem gaussian_integral : GaussianIntegral := by
  intro a s ha hs
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs (inv_pos.mpr ha)
  rw [one_div,inv_inv,← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ) < 2)] at h
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), ← h, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  dsimp only
  rw [smul_eq_mul,← Real.rpow_mul hr'.le,show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one]
  rw [show 2*s-1 = 1+2*(s-1) by ring,Real.rpow_add hr',Real.rpow_one,Real.rpow_two]
  rw [show -(a⁻¹ * r^2) = -r^2 / a by ring]
  ring

variable {a p c σ : ℝ} {e : X} {w : Flow}

private def kernel (p a r : ℝ) : ℝ :=
  r^(2*p) * Real.exp (-r^2 / a)

private theorem kernel_measurable (p a : ℝ) : Measurable (kernel p a) := by
  unfold kernel
  fun_prop

private theorem radial (hG : GaussianIntegral) (hp : -(5/2) < p) (ha : 0 < a) :
    (∫ r in Set.Ioi (0 : ℝ), r^4 * kernel p a r) =
      a^(p+5/2) * Real.Gamma (p+5/2) / 2 := by
  rw [← hG a (p+5/2) ha (by linarith)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  unfold kernel
  dsimp only
  rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr', Nat.cast_ofNat,
    show (4 : ℝ) + 2*p = 2*(p+5/2)-1 by ring]

private theorem radial_mem (hG : GaussianIntegral) (hp : -(5/2) < p) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r^4 * kernel p a r) (Set.Ioi 0) := by
  unfold IntegrableOn
  apply Integrable.of_integral_ne_zero
  rw [radial hG hp ha]
  have hg : 0 < Real.Gamma (p+5/2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private theorem scale_five (hσ : 0 < σ) :
    (σ^2)^(5/2 : ℝ) = σ^5 := by
  rw [← Real.rpow_natCast_mul hσ.le,
    show (↑(2 : ℕ) : ℝ) * (5/2) = ↑(5 : ℕ) by norm_num, Real.rpow_natCast]

private theorem gamma_five_halves :
    4 * π / 3 * Real.Gamma (5/2) = π^(3/2 : ℝ) := by
  rw [show (5/2 : ℝ) = 1/2 + 1 + 1 by norm_num, Real.Gamma_add_one,
    Real.Gamma_add_one, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add Real.pi_pos,
    Real.rpow_one] <;> norm_num
  ring

private theorem density_eq (p c σ : ℝ) (e x : X) :
    ‖x‖^(2*p) * ‖f c σ e x‖^2 =
      c^2 * (‖Radial.V e x‖^2 * kernel p (σ^2) ‖x‖) := by
  have h : Real.exp (-‖x‖^2 / (2 * σ^2)) ^ 2 = Real.exp (-‖x‖^2 / σ^2) := by
    rw [sq, ← Real.exp_add, mul_comm (2 : ℝ) (σ^2), ← div_div, add_halves]
  simp only [f, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h, kernel,
    Radial.V, cross]
  ring

private theorem weighted (hG : GaussianIntegral) (hσ : 0 < σ)
    (hp : -(5/2) < p) (c : ℝ) (e : X) :
    Integrable (fun x : X => ‖x‖^(2*p) * ‖f c σ e x‖^2) ∧
    (∫ x : X, ‖x‖^(2*p) * ‖f c σ e x‖^2) =
      4 * π / 3 * c^2 * ‖e‖^2 * σ^5 * σ^(2*p) * Real.Gamma (p+5/2) := by
  have hs := sq_pos_of_pos hσ
  have hm := kernel_measurable p (σ^2)
  have hi := radial_mem hG hp hs
  simp_rw [density_eq]
  constructor
  · exact (Radial.integrable_norm_V_sq_mul_radial hm hi e).const_mul (c^2)
  · rw [integral_const_mul, Radial.integral_norm_V_sq_mul_radial hm hi,
      radial hG hp hs, Real.rpow_add hs, scale_five hσ,
      ← Real.rpow_two σ, ← Real.rpow_mul hσ.le]
    ring

theorem f_memLp (hG : GaussianIntegral) (hσ : 0 < σ) (c : ℝ) (e : X) :
    MemLp (f c σ e) 2 volume := by
  have hf : Continuous (f c σ e) := by
    unfold f
    simp only [← CurlTests.crossB_apply]
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  simpa only [mul_zero, Real.rpow_zero, one_mul] using
    (weighted hG hσ (p := 0) (by norm_num) c e).1

/-- The whole-space moment converges for all real `p > -5/2`. -/
theorem moment_formula (hG : GaussianIntegral) (hσ : 0 < σ)
    (hp : -(5/2) < p) (hw : ⇑w =ᵐ[volume] f c σ e) :
    Integrable (Wake.momentDensity p 0 w) ∧
    Wake.moment p 0 w =
      4 * π / 3 * c^2 * ‖e‖^2 * σ^5 * σ^(2*p) * Real.Gamma (p+5/2) := by
  have hd : Wake.momentDensity p 0 w =ᵐ[volume]
      fun x => ‖x‖^(2*p) * ‖f c σ e x‖^2 := by
    filter_upwards [hw] with x hx
    simp only [Wake.momentDensity, sub_zero, hx]
  obtain ⟨hi, hv⟩ := weighted hG hσ hp c e
  exact ⟨hi.congr hd.symm, (integral_congr_ae hd).trans hv⟩

private theorem enstrophy_value (hG : GaussianIntegral) (hσ : 0 < σ)
    (hw : ⇑w =ᵐ[volume] f c σ e) :
    enstrophy w = 4 * π / 3 * c^2 * ‖e‖^2 * σ^5 * Real.Gamma (5/2) := by
  rw [enstrophy, sq_integral]
  simpa only [Wake.moment, Wake.momentDensity, mul_zero, Real.rpow_zero,
    one_mul, mul_one, zero_add] using
    (moment_formula hG hσ (p := 0) (by norm_num) hw).2

theorem enstrophy_eq (hG : GaussianIntegral) (hσ : 0 < σ) (he : ‖e‖ = 1)
    (hw : ⇑w =ᵐ[volume] f c σ e) :
    enstrophy w = π^(3/2 : ℝ) * c^2 * σ^5 := by
  rw [enstrophy_value hG hσ hw, he, ← gamma_five_halves]
  ring

theorem moment_eq (hG : GaussianIntegral) (hσ : 0 < σ)
    (hp : -(5/2) < p) (hw : ⇑w =ᵐ[volume] f c σ e) :
    Wake.moment p 0 w =
      enstrophy w * σ^(2*p) * (Real.Gamma (p+5/2) / Real.Gamma (5/2)) := by
  rw [(moment_formula hG hσ hp hw).2, enstrophy_value hG hσ hw]
  have hg : Real.Gamma (5/2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5/2)).ne'
  field_simp [hg]

theorem absolute (hG : GaussianIntegral) (hσ : 0 < σ)
    (hw : ⇑w =ᵐ[volume] f c σ e) :
    Integrable (fun x => ‖x - (0 : X)‖ * ‖w x‖) :=
  Wake.absolute (p := 3) (by norm_num)
    (moment_formula hG hσ (p := 3) (by norm_num) hw).1

theorem impulse_eq (hG : GaussianIntegral) (hσ : 0 < σ)
    (hw : ⇑w =ᵐ[volume] f c σ e) (ρ : ℝ) :
    Wake.globalImpulse ρ 0 w = ((2 * π)^(3/2 : ℝ) * ρ * c * σ^5) • e := by
  have hs : 0 < 2 * σ^2 := by positivity
  have hp : -(5/2 : ℝ) < 0 := by norm_num
  have hm := kernel_measurable 0 (2 * σ^2)
  apply ext_inner_left ℝ
  intro b
  have hpair : (∫ x, ⟪cross b (x-0), w x⟫_ℝ) =
      c * ∫ x, ⟪Radial.V b x, Radial.V e x⟫_ℝ * kernel 0 (2 * σ^2) ‖x‖ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    simp only [sub_zero, hx, f, real_inner_smul_right, kernel, mul_zero,
      Real.rpow_zero, one_mul, Radial.V, cross]
    ring
  rw [Wake.impulse_pairing (absolute hG hσ hw), hpair, real_inner_smul_right,
    Radial.integral_inner_V_mul_radial hm (radial_mem hG hp hs),
    radial hG hp hs, zero_add,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg σ), scale_five hσ,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le,
    ← gamma_five_halves, show (5/2 : ℝ) = 1 + 3/2 by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  ring

end Vortex.Gaussian
end
