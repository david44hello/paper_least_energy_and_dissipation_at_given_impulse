-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.HillModel

@[expose] public section
noncomputable section

open Metric Real
open scoped InnerProductSpace

namespace Vortex.ClassicalHill

variable {R : ℝ}

-- The product norm gives d = max R ‖y‖ when R > 0.
private def normalizedPair (R : ℝ) (y : X) : ℝ × X :=
  ‖(R,y)‖⁻¹ • (R,y)

private theorem radius_le (R : ℝ) (y : X) : R ≤ ‖(R,y)‖ := by
  change R ≤ max ‖R‖ ‖y‖
  rw [Real.norm_eq_abs]
  exact (le_abs_self R).trans (le_max_left _ _)

private theorem norm_normalizedPair (hr : 0 < R) (y : X) :
    ‖normalizedPair R y‖ = 1 := by
  rw [normalizedPair, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (hr.trans_le (radius_le R y)).ne']

private theorem normalizedPair_sub (hr : 0 < R) (x y : X) :
    ‖normalizedPair R x - normalizedPair R y‖ ≤ 2 / R * ‖x-y‖ := by
  have cancel (z : X) : ‖(R,z)‖ • normalizedPair R z = (R,z) := by
    rw [normalizedPair, smul_inv_smul₀ (hr.trans_le (radius_le R z)).ne']
  have he : ‖(R,x)‖ • (normalizedPair R x - normalizedPair R y) =
      (R,x) - (R,y) - (‖(R,x)‖ - ‖(R,y)‖) • normalizedPair R y := by
    rw [smul_sub, sub_smul, cancel x, cancel y]
    abel
  have hxy : ‖(R,x) - (R,y)‖ = ‖x-y‖ := by
    change max ‖R-R‖ ‖x-y‖ = ‖x-y‖
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  have h := norm_sub_le ((R,x) - (R,y))
    ((‖(R,x)‖ - ‖(R,y)‖) • normalizedPair R y)
  rw [← he, norm_smul, norm_norm, norm_smul, Real.norm_eq_abs,
    norm_normalizedPair hr, mul_one] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm _ R, ← hxy, two_mul]
  exact (mul_le_mul_of_nonneg_right (radius_le R x) (norm_nonneg _)).trans
    (h.trans (add_le_add le_rfl (abs_norm_sub_norm_le _ _)))

private def scaledCore (R ρ : ℝ) (I : X) (w : ℝ × X) : X :=
  w.1 ^ 3 • core R ρ I (R • w.2)

private theorem scaledCore_smooth (R ρ : ℝ) (I : X) :
    ContDiff ℝ 1 (scaledCore R ρ I) := by
  have hc : ContDiff ℝ 1 (core R ρ I) := by
    unfold core
    exact contDiff_const.add
      ((contDiff_const (c := 5 / (4*π*ρ*R^5))).smul (Cutoff.q_smooth R I))
  have hz : ContDiff ℝ 1 (fun w : ℝ × X => w.1 ^ 3) := by fun_prop
  have hp : ContDiff ℝ 1 (fun w : ℝ × X => R • w.2) := by fun_prop
  exact hz.smul (hc.comp hp)

private theorem profile_eq_scaledCore (hr : 0 < R) (ρ : ℝ) (o I x : X) :
    profile R ρ o I x = scaledCore R ρ I (normalizedPair R (x-o)) := by
  unfold profile
  generalize x - o = y
  change (if ‖y‖ < R then core R ρ I y else far R ρ I y) =
    ((max ‖R‖ ‖y‖)⁻¹ * R) ^ 3 • core R ρ I (R • ((max ‖R‖ ‖y‖)⁻¹ • y))
  rw [Real.norm_of_nonneg hr.le]
  split_ifs with hy
  · rw [max_eq_left hy.le, inv_mul_cancel₀ hr.ne', one_pow, one_smul,
      smul_inv_smul₀ hr.ne']
  have h := le_of_not_gt hy
  have hn := hr.trans_le h
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp [far, core]
  rw [max_eq_right h, far, SheetDecay.grad_phi R I hn, core, Swirl.q,
    real_inner_smul_right, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hr.le, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hn.ne', mul_one]
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [Real.pi_ne_zero, hρ, hr.ne', hn.ne']
  ring

theorem regular (hr : 0 < R) (ρ : ℝ) (o I : X) :
    ∃ K : NNReal, LipschitzWith K (profile R ρ o I) := by
  have hf := scaledCore_smooth R ρ I
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℝ × X) 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp [mem_closedBall]))
  have hm (z : X) : normalizedPair R z ∈ closedBall (0 : ℝ × X) 1 := by
    simpa only [mem_closedBall, dist_zero_right] using (norm_normalizedPair hr z).le
  refine ⟨Real.toNNReal (C * (2 / R)), LipschitzWith.of_dist_le' fun x y => ?_⟩
  simp only [dist_eq_norm, profile_eq_scaledCore hr, mul_assoc C]
  have hd := normalizedPair_sub hr (x-o) (y-o)
  rw [sub_sub_sub_cancel_right] at hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hC₀)
  apply (convex_closedBall (0 : ℝ × X) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hf.differentiable (by simp) u) hC
  all_goals exact hm _

end Vortex.ClassicalHill
end
