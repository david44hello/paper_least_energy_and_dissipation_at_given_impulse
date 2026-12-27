-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.WakeEquality

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.RateEq

set_option autoImplicit false

open Wake

variable {p ρ μ R c : ℝ} {o e : X} {w : Flow}

private theorem flow_ne_zero (hi : globalImpulse ρ o w ≠ 0) : w ≠ 0 := by
  intro hw
  apply hi
  subst w
  have hz : (∫ x, cross (x-o) ((0 : Flow) x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero X 2 (volume : Measure X)] with x hx
    simp [cross]
  rw [globalImpulse, hz, smul_zero]

theorem Dp_eq (hp : 5/2 < p) (hm : Integrable (momentDensity p o w))
    (hi : globalImpulse ρ o w ≠ 0) :
    Stroke.Dp p (cpSq p) ρ ‖globalImpulse ρ o w‖ (moment p o w) =
      (‖globalImpulse ρ o w‖^2 / (cpSq p * ρ^2 * moment p o w ^ (5/(2*p)))) ^
        (2*p/(2*p-5)) := by
  rw [Stroke.Dp_of_moment_pos hp (moment_positive hm (flow_ne_zero hi)), sq_abs]

theorem rate_iff_interpolation (hp : 5/2 < p) (hm : Integrable (momentDensity p o w))
    (hρ : 0 < ρ) (hμ : 0 < μ) (hi : globalImpulse ρ o w ≠ 0) :
    μ * Stroke.Dp p (cpSq p) ρ ‖globalImpulse ρ o w‖ (moment p o w) ≤ dissipation μ w ↔
      ‖globalImpulse ρ o w‖^2 ≤ sharp p ρ (enstrophy w) (moment p o w) := by
  have hM := moment_positive hm (flow_ne_zero hi)
  have hZ : 0 ≤ enstrophy w := sq_nonneg _
  rw [dissipation, mul_le_mul_iff_right₀ hμ, Stroke.Dp_of_moment_pos hp hM,
    ← Stroke.global_wake_iff hp (cpSq_pos hp) hρ hM hZ, sq_abs, sharp]

theorem rate_eq_iff_interpolation (hp : 5/2 < p) (hm : Integrable (momentDensity p o w))
    (hρ : 0 < ρ) (hμ : 0 < μ) (hi : globalImpulse ρ o w ≠ 0) :
    dissipation μ w = μ * Stroke.Dp p (cpSq p) ρ ‖globalImpulse ρ o w‖ (moment p o w) ↔
      ‖globalImpulse ρ o w‖^2 = sharp p ρ (enstrophy w) (moment p o w) := by
  have hM := moment_positive hm (flow_ne_zero hi)
  have hK := cpSq_pos hp
  have hZ : 0 ≤ enstrophy w := sq_nonneg _
  have ha : 0 < (2*p-5)/(2*p) :=
    div_pos (by linarith only [hp]) (by linarith only [hp])
  have hd : 0 < cpSq p * ρ^2 * moment p o w ^ (5/(2*p)) := by positivity
  have hq := div_nonneg (sq_nonneg ‖globalImpulse ρ o w‖) hd.le
  rw [dissipation, mul_right_inj' hμ.ne', eq_comm, Dp_eq hp hm hi,
    ← inv_div (2*p-5) (2*p),
    ← Real.rpow_left_inj (Real.rpow_nonneg hq _) hZ ha.ne',
    ← Real.rpow_mul hq, inv_mul_cancel₀ ha.ne', Real.rpow_one,
    div_eq_iff hd.ne', sharp, mul_left_comm, ← mul_assoc]

theorem rate_eq (hp : 5/2 < p) (hm : Integrable (momentDensity p o w))
    (hρ : 0 < ρ) (hμ : 0 < μ) :
    (globalImpulse ρ o w = 0 →
      (dissipation μ w = μ * Stroke.Dp p (cpSq p) ρ ‖globalImpulse ρ o w‖ (moment p o w) ↔
        w = 0)) ∧
    (globalImpulse ρ o w ≠ 0 →
      (dissipation μ w = μ * Stroke.Dp p (cpSq p) ρ ‖globalImpulse ρ o w‖ (moment p o w) ↔
        ∃ (e : X) (R c : ℝ), ‖e‖ = 1 ∧ 0 < R ∧ c ≠ 0 ∧
          ⇑w =ᵐ[volume] profileAt p R c o e)) := by
  constructor
  · intro hi
    rw [hi, norm_zero, Stroke.Dp_zero_impulse, dissipation, mul_right_inj' hμ.ne',
      enstrophy, sq_eq_zero_iff, norm_eq_zero]
  · intro hi
    rw [rate_eq_iff_interpolation hp hm hρ hμ hi, (Wake.interpolation hp hm hρ).2.2.2]
    constructor
    · rintro ⟨b, r, a, hb, hr, hw⟩
      refine ⟨b, r, a, hb, hr, ?_, hw⟩
      intro ha
      apply flow_ne_zero hi
      apply Lp.ext
      filter_upwards [hw, Lp.coeFn_zero X 2 (volume : Measure X)] with x hx h0
      rw [hx, h0, profileAt, ha, zero_div, zero_smul, Pi.zero_apply]
    · rintro ⟨b, r, a, hb, hr, _, hw⟩
      exact ⟨b, r, a, hb, hr, hw⟩

theorem sharpness (hρ : 0 < ρ) (hp : 5/2 < p) (hμ : 0 < μ)
    (hR : 0 < R) (o : X) (he : ‖e‖ = 1) (hc : c ≠ 0) :
    ∃ w ∈ sol, ⇑w =ᵐ[volume] profileAt p R c o e ∧
      ContDiff ℝ (⌊2*p⌋₊ : ℕ) (profileAt p R c o e) ∧
      (∀ x, WakeDivergence.div (profileAt p R c o e) x = 0) ∧
      w ≠ 0 ∧ Integrable (momentDensity p o w) ∧ globalImpulse ρ o w ≠ 0 ∧
      ‖globalImpulse ρ o w‖^2 = sharp p ρ (enstrophy w) (moment p o w) ∧
      dissipation μ w = μ * Stroke.Dp p (cpSq p) ρ ‖globalImpulse ρ o w‖ (moment p o w) := by
  obtain ⟨w, hs, hw, hreg, hdiv, hne, hm, hi, heq⟩ :=
    Wake.sharpness hρ hp hR o he hc
  exact ⟨w, hs, hw, hreg, hdiv, hne, hm, hi, heq,
    (rate_eq_iff_interpolation hp hm hρ hμ hi).mpr heq⟩

theorem sharpness_smooth_rate {n : ℕ} (hρ : 0 < ρ) (hn : 3 ≤ n) (hμ : 0 < μ)
    (hR : 0 < R) (o : X) (he : ‖e‖ = 1) (hc : c ≠ 0) :
    ∃ w ∈ sol, ⇑w =ᵐ[volume] profileAt n R c o e ∧
      ContDiff ℝ ∞ (profileAt n R c o e) ∧
      (∀ x, WakeDivergence.div (profileAt n R c o e) x = 0) ∧
      w ≠ 0 ∧ Integrable (momentDensity n o w) ∧ globalImpulse ρ o w ≠ 0 ∧
      ‖globalImpulse ρ o w‖^2 = sharp n ρ (enstrophy w) (moment n o w) ∧
      dissipation μ w = μ * Stroke.Dp n (cpSq n) ρ ‖globalImpulse ρ o w‖ (moment n o w) := by
  have hp : 5/2 < (n : ℝ) := by
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨w, hs, hw, _, hdiv, hne, hm, hi, heq, hd⟩ :=
    RateEq.sharpness hρ hp hμ hR o he hc
  exact ⟨w, hs, hw, Wake.translated_smooth n hR c o e, hdiv, hne, hm, hi, heq, hd⟩

theorem sharpness_smooth {n : ℕ} (hρ : 0 < ρ) (hn : 3 ≤ n)
    (hR : 0 < R) (o : X) (he : ‖e‖ = 1) (hc : c ≠ 0) :
    ∃ w ∈ sol, ⇑w =ᵐ[volume] profileAt n R c o e ∧
      ContDiff ℝ ∞ (profileAt n R c o e) ∧
      (∀ x, WakeDivergence.div (profileAt n R c o e) x = 0) ∧
      w ≠ 0 ∧ Integrable (momentDensity n o w) ∧ globalImpulse ρ o w ≠ 0 ∧
      ‖globalImpulse ρ o w‖^2 = sharp n ρ (enstrophy w) (moment n o w) ∧
      dissipation 1 w = Stroke.Dp n (cpSq n) ρ ‖globalImpulse ρ o w‖ (moment n o w) := by
  simpa only [one_mul] using sharpness_smooth_rate hρ hn one_pos hR o he hc

theorem cpSq_formula (p : ℝ) :
    cpSq p = 2 * π^2 /
      (3 * sin (5*π/(2*p)) * (5 : ℝ)^(5/(2*p)) * (2*p-5)^(1-5/(2*p))) :=
  rfl

theorem cpSq_tendsto_hill : Tendsto cpSq atTop (𝓝 (2 * π / 15)) :=
  Vortex.cpSq_limit

theorem hill_coefficient : 15 / (2 * π) = (2 * π / 15)⁻¹ :=
  (inv_div (2 * π) 15).symm

theorem inv_cpSq_tendsto_hill :
    Tendsto (fun p : ℝ => (cpSq p)⁻¹) atTop (𝓝 (15 / (2 * π))) := by
  rw [hill_coefficient]
  exact cpSq_tendsto_hill.inv₀ (by positivity)

end Vortex.RateEq
end
