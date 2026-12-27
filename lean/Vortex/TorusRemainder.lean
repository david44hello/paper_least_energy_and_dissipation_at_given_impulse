-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.TorusGap

@[expose] public section
noncomputable section

open Asymptotics Filter Real
open scoped Topology

namespace Vortex

private lemma thin_scale_tendsto {R : ℝ} (hR : 0 < R) :
    Tendsto (fun a : ℝ => a ^ 2 * log (R / a) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun a : ℝ => 4 * R * a) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.const_mul (4 * R)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun a => mul_nonneg (sq_nonneg a) (sq_nonneg (log (R / a)))
  filter_upwards [self_mem_nhdsWithin, hid.eventually (Iio_mem_nhds hR)] with a ha haR
  change 0 < a at ha
  change a < R at haR
  have hl : 0 ≤ log (R / a) := log_nonneg ((one_le_div₀ ha).mpr haR.le)
  have he : log (R / a) ≤ 2 * exp (log (R / a) / 2) := by
    linarith only [Real.add_one_le_exp (log (R / a) / 2)]
  have hs := pow_le_pow_left₀ hl he 2
  rw [mul_pow, sq (exp (log (R / a) / 2)), ← Real.exp_add, add_halves,
    Real.exp_log (div_pos hR ha)] at hs
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg a)).trans_eq (by
    field_simp [ha.ne']; ring)

section

variable {ρ R Γ : ℝ} {M I J : ℝ → ℝ}
    (hρ : 0 < ρ) (hR : 0 < R)
    (hM : ∀ᶠ a in 𝓝[>] (0 : ℝ), 2 * π ^ 2 * ρ * R * a ^ 2 ≤ M a)
    (hI : (fun a => I a - Γ * J a) =O[𝓝[>] (0 : ℝ)]
      (fun a => ρ * Γ * a ^ 2 * log (R / a)))

include hρ hR hM hI

theorem thin_residual_isBigO :
    (fun a => (I a - Γ * J a) ^ 2 / (2 * M a)) =O[𝓝[>] (0 : ℝ)]
      (fun a => a ^ 2 * log (R / a) ^ 2) := by
  let k := 2 * π ^ 2 * ρ * R
  have hk : 0 < k := by
    unfold k
    positivity
  obtain ⟨c, hc⟩ := isBigO_iff.mp hI
  apply isBigO_iff.mpr
  use c ^ 2 * (ρ * Γ) ^ 2 / (2 * k)
  filter_upwards [self_mem_nhdsWithin, hM, hc] with a ha hm hi
  change 0 < a at ha
  change k * a ^ 2 ≤ M a at hm
  have hm0 : 0 < M a := (mul_pos hk (pow_pos ha 2)).trans_le hm
  have hs := pow_le_pow_left₀ (norm_nonneg (I a - Γ * J a)) hi 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc
    (I a - Γ * J a) ^ 2 ≤ c ^ 2 * (ρ * Γ * a ^ 2 * log (R / a)) ^ 2 := hs
    _ = c ^ 2 * (ρ * Γ) ^ 2 / (2 * k) * (a ^ 2 * log (R / a) ^ 2) *
        (2 * (k * a ^ 2)) := by field_simp [hk.ne']
    _ ≤ c ^ 2 * (ρ * Γ) ^ 2 / (2 * k) * (a ^ 2 * log (R / a) ^ 2) *
        (2 * M a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)

theorem thin_residual_tendsto :
    Tendsto (fun a => (I a - Γ * J a) ^ 2 / (2 * M a)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (thin_residual_isBigO hρ hR hM hI).trans_tendsto (thin_scale_tendsto hR)

variable {L : ℝ → ℝ}
    (hL : (fun a => L a - R * (log (8 * R / a) - 2)) =O[𝓝[>] (0 : ℝ)]
      (fun a => (a / R) ^ 2 * log (R / a) ^ 2))

include hL

theorem thin_gap_tendsto :
    Tendsto (fun a => ρ * Γ ^ 2 * R / 2 * (log (8 * R / a) - 7 / 4) -
      (ρ * Γ ^ 2 / 2 * L a + (I a - Γ * J a) ^ 2 / (2 * M a)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ρ * Γ ^ 2 * R / 8)) := by
  have hs : Tendsto (fun a : ℝ => (a / R) ^ 2 * log (R / a) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_pow, div_mul_eq_mul_div, zero_div] using
      (thin_scale_tendsto hR).div_const (R ^ 2)
  have he := (hL.trans_tendsto hs).const_mul (ρ * Γ ^ 2 / 2)
  have hc : Tendsto (fun _ : ℝ => ρ * Γ ^ 2 * R / 8)
      (𝓝[>] 0) (𝓝 (ρ * Γ ^ 2 * R / 8)) := tendsto_const_nhds
  have h : Tendsto (fun a => ρ * Γ ^ 2 * R / 8 -
      ρ * Γ ^ 2 / 2 * (L a - R * (log (8 * R / a) - 2)) -
      (I a - Γ * J a) ^ 2 / (2 * M a))
      (𝓝[>] (0 : ℝ)) (𝓝 (ρ * Γ ^ 2 * R / 8)) := by
    simpa only [mul_zero, sub_zero] using
      (hc.sub he).sub (thin_residual_tendsto hρ hR hM hI)
  exact h.congr fun a => by ring

theorem thin_gap_eventually_strict (hΓ : Γ ≠ 0) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ρ * Γ ^ 2 / 2 * L a + (I a - Γ * J a) ^ 2 / (2 * M a) <
        ρ * Γ ^ 2 * R / 2 * (log (8 * R / a) - 7 / 4) := by
  have hp : 0 < ρ * Γ ^ 2 * R / 8 :=
    div_pos (mul_pos (mul_pos hρ (sq_pos_of_ne_zero hΓ)) hR) (by norm_num)
  filter_upwards [(thin_gap_tendsto hρ hR hM hI hL).eventually (Ioi_mem_nhds hp)] with a ha
  exact sub_pos.mp ha

end

theorem exists_impulse_residual_gt (ρ R Γ J : ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ I : ℝ, I ≠ Γ * J ∧ ρ * Γ ^ 2 * R / 8 < (I - Γ * J) ^ 2 / (2 * M) := by
  let t := ρ * Γ ^ 2 * R / 8 * (2 * M)
  use Γ * J + (|t| + 1)
  constructor
  · exact ne_of_gt (by linarith only [abs_nonneg t])
  · rw [add_sub_cancel_left, lt_div_iff₀ (by positivity)]
    change t < (|t| + 1) ^ 2
    linarith only [le_abs_self t, abs_nonneg t, sq_nonneg |t|]

end Vortex
end
