-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.WakeLaw

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.WakeAttainer

open Vortex.Wake

set_option autoImplicit false

variable {ρ p R : ℝ} {e : X}

theorem profile_weight_integrable (hp : 5/2 < p) (hR : 0 < R) (c : ℝ)
    (o : X) (he : ‖e‖ = 1) :
    Integrable (fun x => weight p R o x * ‖profileAt p R c o e x‖^2) := by
  have h := (angular_positive hp hR).trans_eq (angular_value hp hR o he).symm
  refine ((Integrable.of_integral_ne_zero h.ne').const_mul (c^2)).congr ?_
  refine ae_of_all _ fun x => ?_
  simp only [profileAt, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [(weight_pos p hR o x).ne']

theorem profile_memLp (hp : 5/2 < p) (hR : 0 < R) (c : ℝ)
    (o : X) (he : ‖e‖ = 1) :
    MemLp (profileAt p R c o e) 2 volume := by
  have hcross : Continuous (fun x => cross e (x-o)) := by
    simp only [← CurlTests.crossB_apply]
    fun_prop
  have hf : Measurable (profileAt p R c o e) := by
    unfold profileAt
    exact ((measurable_const (a := c)).div (measurable_weight p R o)).smul
      hcross.measurable
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  refine (profile_weight_integrable hp hR c o he).mono'
    (hf.norm.pow_const (2 : ℕ)).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply le_mul_of_one_le_left (sq_nonneg _)
  unfold weight
  exact le_add_of_nonneg_right (by positivity)

variable {c : ℝ} {o : X} {w : Flow}

theorem profile_moment (hp : 5/2 < p) (hR : 0 < R) (he : ‖e‖ = 1)
    (hw : ⇑w =ᵐ[volume] profileAt p R c o e) :
    Integrable (momentDensity p o w) := by
  refine ((profile_weight_integrable hp hR c o he).const_mul (R^(2*p))).mono' ?_ ?_
  · have hr : Measurable (fun x : X => ‖x-o‖^(2*p)) := by fun_prop
    unfold momentDensity
    exact hr.aestronglyMeasurable.mul (norm_integrable w).aestronglyMeasurable
  · filter_upwards [hw] with x hx
    have h := congrFun (weight_expand p hR o w) x
    simp only [Pi.add_apply] at h
    have hn : 0 ≤ momentDensity p o w x := by
      unfold momentDensity
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn, ← hx, h, mul_add,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hR (2*p)).ne']
    exact le_add_of_nonneg_left (by positivity)

theorem profile_nonzero (hρ : 0 < ρ) (hp : 5/2 < p) (hR : 0 < R)
    (he : ‖e‖ = 1) (hc : c ≠ 0)
    (hw : ⇑w =ᵐ[volume] profileAt p R c o e) :
    w ≠ 0 ∧ globalImpulse ρ o w ≠ 0 := by
  have hpair : (∫ x, ⟪cross e (x-o), w x⟫_ℝ) = c * angular p R := by
    rw [← angular_value hp hR o he, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx, profileAt, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_eq_mul_div, mul_div_assoc]
  have hn := mul_ne_zero hc (angular_positive hp hR).ne'
  rw [← hpair] at hn
  constructor
  · intro hz
    apply hn
    rw [hz]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero X 2 (volume : Measure X)] with x hx
    simp
  · intro hz
    have h := impulse_pairing (absolute hp (profile_moment hp hR he hw)) ρ e
    rw [hz, inner_zero_right] at h
    exact (mul_ne_zero (half_pos hρ).ne' hn) h.symm

theorem exists_attainer_with_impulse (hρ : 0 < ρ) (hp : 5/2 < p) (hR : 0 < R)
    (o : X) (he : ‖e‖ = 1) (hc : c ≠ 0) :
    ∃ w : Flow, ⇑w =ᵐ[volume] profileAt p R c o e ∧ w ≠ 0 ∧
      Integrable (momentDensity p o w) ∧ globalImpulse ρ o w ≠ 0 ∧
      ‖globalImpulse ρ o w‖^2 = sharp p ρ (enstrophy w) (moment p o w) := by
  have hf := profile_memLp hp hR c o he
  let w : Flow := hf.toLp (profileAt p R c o e)
  have hw : ⇑w =ᵐ[volume] profileAt p R c o e := hf.coeFn_toLp
  have hm := profile_moment hp hR he hw
  obtain ⟨hn, hi⟩ := profile_nonzero hρ hp hR he hc hw
  exact ⟨w, hw, hn, hm, hi,
    (sharp_nonzero hp hm hn hρ).2.mpr ⟨e, R, c, he, hR, hw⟩⟩

theorem exists_attainer (hρ : 0 < ρ) (hp : 5/2 < p) (hR : 0 < R)
    (o : X) (he : ‖e‖ = 1) (hc : c ≠ 0) :
    ∃ w : Flow, ⇑w =ᵐ[volume] profileAt p R c o e ∧ w ≠ 0 ∧
      Integrable (momentDensity p o w) ∧
      ‖globalImpulse ρ o w‖^2 = sharp p ρ (enstrophy w) (moment p o w) := by
  obtain ⟨w, hw, hn, hm, _, heq⟩ :=
    exists_attainer_with_impulse hρ hp hR o he hc
  exact ⟨w, hw, hn, hm, heq⟩

end Vortex.WakeAttainer
end
