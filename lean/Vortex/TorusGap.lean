-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Imports

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Asymptotics

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun a : ℝ => a * log a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set c : ℝ := 2 / ε with hc_def
  have hc : 0 < c := div_pos (by norm_num : (0 : ℝ) < 2) hε
  set δ : ℝ := min 1 (ε / (2 * c))
  have hδ : 0 < δ :=
    lt_min (by norm_num : (0 : ℝ) < 1) (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hc))
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), dist a 0 < δ :=
    Metric.tendsto_nhds.mp hid δ hδ
  filter_upwards [self_mem_nhdsWithin, hsmall] with a ha hdist
  have ha_pos : 0 < a := Set.mem_Ioi.mp ha
  rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos] at hdist
  have ha_lt_one : a < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have ha_lt_bound : a < ε / (2 * c) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hlog_neg : log a < 0 := by
    have h1 := Real.add_one_le_exp (log a)
    rw [Real.exp_log ha_pos] at h1
    linarith
  have hmul_neg : a * log a < 0 := mul_neg_of_pos_of_neg ha_pos hlog_neg
  have hca_pos : 0 < c * a := mul_pos hc ha_pos
  have hinv_pos : 0 < (c * a)⁻¹ := inv_pos.mpr hca_pos
  have h2 := Real.add_one_le_exp (log (c * a)⁻¹)
  rw [Real.exp_log hinv_pos, Real.log_inv, Real.log_mul hc.ne' ha_pos.ne'] at h2
  have h3 := Real.add_one_le_exp (log c)
  rw [Real.exp_log hc] at h3
  have hneg_log : -log a ≤ (c * a)⁻¹ + c := by linarith
  have h4 : a * (-log a) ≤ a * ((c * a)⁻¹ + c) :=
    mul_le_mul_of_nonneg_left hneg_log ha_pos.le
  have hca_eq : a * (c * a)⁻¹ = c⁻¹ := by
    apply mul_left_cancel₀ hc.ne'
    rw [mul_inv_cancel₀ hc.ne', ← mul_assoc, mul_inv_cancel₀ hca_pos.ne']
  have h5 : a * ((c * a)⁻¹ + c) = c⁻¹ + a * c := by
    rw [mul_add, hca_eq]
  have hc_inv : c⁻¹ = ε / 2 := by
    apply mul_left_cancel₀ hc.ne'
    rw [mul_inv_cancel₀ hc.ne', hc_def]
    have h1 : 2 / ε * (ε / 2) = (2 / ε * ε) / 2 := by ring
    rw [h1, div_mul_cancel₀ _ hε.ne']
    norm_num
  have hac_lt : a * c < ε / 2 := by
    have hlt : a * c < ε / (2 * c) * c := mul_lt_mul_of_pos_right ha_lt_bound hc
    have hrhs : ε / (2 * c) * c = ε / 2 := by
      rw [← div_div, div_mul_cancel₀ _ hc.ne']
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_neg hmul_neg]
  have hneg_eq : -(a * log a) = a * (-log a) := by ring
  linarith

private lemma tendsto_mul_log_div {R : ℝ} (hR : 0 < R) :
    Tendsto (fun a : ℝ => a * log (R / a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun a : ℝ => a * log R) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.mul_const (log R)
  have h12 : Tendsto (fun a : ℝ => a * log R - a * log a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using h1.sub tendsto_mul_log_nhdsGT_zero
  refine h12.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha0 : a ≠ 0 := (Set.mem_Ioi.mp ha).ne'
  rw [Real.log_div hR.ne' ha0, mul_sub]

private lemma tendsto_div_sq_mul_log_sq {R : ℝ} (hR : 0 < R) :
    Tendsto (fun a : ℝ => (a / R) ^ 2 * log (R / a) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun a : ℝ => a * log (R / a) / R) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_mul_log_div hR).div_const R
  have h2 : Tendsto (fun a : ℝ => (a * log (R / a) / R) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using h1.pow 2
  refine h2.congr fun a => ?_
  rw [← mul_pow, div_mul_eq_mul_div]

private lemma tendsto_impulse_div {ρ R Γ : ℝ} (hR : 0 < R) (I J : ℝ → ℝ)
    (hI : (fun a => I a - Γ * J a) =O[𝓝[>] (0 : ℝ)]
      (fun a => ρ * Γ * a ^ 2 * log (R / a))) :
    Tendsto (fun a => (I a - Γ * J a) / a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hI_inv : (fun a => (I a - Γ * J a) * a⁻¹) =O[𝓝[>] (0 : ℝ)]
      (fun a => ρ * Γ * a ^ 2 * log (R / a) * a⁻¹) :=
    hI.mul (isBigO_refl (fun a : ℝ => a⁻¹) (𝓝[>] (0 : ℝ)))
  have h_rhs0 : Tendsto (fun a => ρ * Γ * (a * log (R / a))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_mul_log_div hR).const_mul (ρ * Γ)
  have h_rhs : Tendsto (fun a => ρ * Γ * a ^ 2 * log (R / a) * a⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine h_rhs0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 : a ≠ 0 := (Set.mem_Ioi.mp ha).ne'
    have h1 : ρ * Γ * a ^ 2 * log (R / a) * a⁻¹ = ρ * Γ * (a * a⁻¹ * a * log (R / a)) := by ring
    rw [h1, mul_inv_cancel₀ ha0, one_mul]
  simpa [div_eq_mul_inv] using hI_inv.trans_tendsto h_rhs

private lemma tendsto_impulse_rem {ρ R Γ : ℝ} (hr : 0 < ρ) (hR : 0 < R)
    (M I J : ℝ → ℝ)
    (hM : Tendsto (fun a => M a / (ρ * R * a ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 (4 * π ^ 2)))
    (hI : (fun a => I a - Γ * J a) =O[𝓝[>] (0 : ℝ)]
      (fun a => ρ * Γ * a ^ 2 * log (R / a))) :
    Tendsto (fun a => (I a - Γ * J a) ^ 2 / (2 * M a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnum : Tendsto (fun a => ((I a - Γ * J a) / a) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_impulse_div hR I J hI).pow 2
  have hden_tendsto : Tendsto (fun a => 2 * (M a / (ρ * R * a ^ 2)) * (ρ * R))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (4 * π ^ 2) * (ρ * R))) :=
    (hM.const_mul 2).mul_const (ρ * R)
  have hden_pos : 0 < 2 * (4 * π ^ 2) * (ρ * R) :=
    mul_pos
      (mul_pos (by norm_num : (0 : ℝ) < 2)
        (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos Real.pi_pos 2)))
      (mul_pos hr hR)
  have hquot := hnum.div hden_tendsto hden_pos.ne'
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Pi.div_apply]
  have ha0 : a ≠ 0 := (Set.mem_Ioi.mp ha).ne'
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  have hden : 2 * (M a / (ρ * R * a ^ 2)) * (ρ * R) = 2 * M a / a ^ 2 := by
    rw [eq_div_iff ha2]
    have h1 : 2 * (M a / (ρ * R * a ^ 2)) * (ρ * R) * a ^ 2 =
        2 * (M a / (ρ * R * a ^ 2) * (ρ * R * a ^ 2)) := by ring
    rw [h1, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hr.ne' hR.ne') ha2)]
  rw [hden, div_pow, div_div, mul_comm (a ^ 2), div_mul_cancel₀ _ ha2]

theorem thin_remainder {ρ R Γ : ℝ} (hr : 0 < ρ) (hR : 0 < R)
    (L M I J : ℝ → ℝ)
    (hL : (fun a => L a - R * (log (8*R/a) - 2)) =O[𝓝[>] (0:ℝ)]
      (fun a => (a/R)^2 * log (R/a)^2))
    (hM : Tendsto (fun a => M a / (ρ * R * a^2)) (𝓝[>] (0:ℝ)) (𝓝 (4*π^2)))
    (hI : (fun a => I a - Γ * J a) =O[𝓝[>] (0:ℝ)]
      (fun a => ρ * Γ * a^2 * log (R/a))) :
    Tendsto (fun a => ρ * Γ^2 * R / 2 * (log (8*R/a) - 7/4) -
      (ρ * Γ^2 / 2 * L a + (I a - Γ * J a)^2 / (2 * M a)))
      (𝓝[>] (0:ℝ)) (𝓝 (ρ * Γ^2 * R / 8)) := by
  have hL_zero : Tendsto (fun a => L a - R * (log (8*R/a) - 2)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    hL.trans_tendsto (tendsto_div_sq_mul_log_sq hR)
  have hL_err : Tendsto (fun a => ρ * Γ^2 / 2 * (L a - R * (log (8*R/a) - 2)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using hL_zero.const_mul (ρ * Γ^2 / 2)
  have hrem : Tendsto (fun a => (I a - Γ * J a)^2 / (2 * M a)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_impulse_rem hr hR M I J hM hI
  have hconst : Tendsto (fun _ : ℝ => ρ * Γ^2 * R / 8)
      (𝓝[>] (0:ℝ)) (𝓝 (ρ * Γ^2 * R / 8)) :=
    tendsto_const_nhds
  have hcomb : Tendsto (fun a => ρ * Γ^2 * R / 8 -
      ρ * Γ^2 / 2 * (L a - R * (log (8*R/a) - 2)) -
      (I a - Γ * J a)^2 / (2 * M a))
      (𝓝[>] (0:ℝ)) (𝓝 (ρ * Γ^2 * R / 8)) := by
    simpa using (hconst.sub hL_err).sub hrem
  exact hcomb.congr fun a => by ring

end Vortex
end
