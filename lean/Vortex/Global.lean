-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Radial
public import Vortex.WakeSetup

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Wake
variable {p R ρ : ℝ} {o e : X} {w : Flow}

theorem measurable_weight (p R : ℝ) (o : X) : Measurable (weight p R o) := by
  unfold weight
  fun_prop

theorem radial_sq (hp : 5/2 < p) (hR : 0 < R) (o : X) :
    0 < ∫ x, ‖x-o‖^2 / weight p R o x := by
  let f := fun r : ℝ => (1 + (r/R)^(2*p))⁻¹
  have h := Radial.integral_norm_sq_sub_mul_radial f o
  rw [show (fun x : X => ‖x-o‖^2 / weight p R o x) =
    (fun x => ‖x-o‖^2 * f ‖x-o‖) from funext fun _ => div_eq_mul_inv _ _, h]
  apply mul_pos (by positivity)
  simpa only [f, div_eq_mul_inv] using weight_radial_pos hp hR

theorem absolute (hp : 5/2 < p) (hm : Integrable (momentDensity p o w)) :
    Integrable (fun x => ‖x-o‖ * ‖w x‖) := by
  have h := radial_sq hp one_pos o
  exact (WeightedCS.weighted_cs (fun x => x-o) w (weight p 1 o)
    (weight_pos p one_pos o) (measurable_weight _ _ _)
    (continuous_id.sub continuous_const).aestronglyMeasurable (Lp.aestronglyMeasurable w)
    (Integrable.of_integral_ne_zero h.ne') (weight_integrable hm one_pos) h).1

def angular (p R : ℝ) := 4 * π^2 * R^5 / (3*p*sin (5*π/(2*p)))

theorem angular_positive (hp : 5/2 < p) (hR : 0 < R) : 0 < angular p R := by
  have h : 0 < p := by linarith
  have hs := reflection_pos hp
  unfold angular
  positivity

theorem angular_value (hp : 5/2 < p) (hR : 0 < R) (o : X) (he : ‖e‖ = 1) :
    (∫ x, ‖cross e (x-o)‖^2 / weight p R o x) = angular p R := by
  let f := fun r : ℝ => (1 + (r/R)^(2*p))⁻¹
  have hf : Measurable f := by unfold f; fun_prop
  have h := Radial.integral_inner_V_sub_mul_radial hf (weight_radial_mem hp hR) e e o
  simp only [real_inner_self_eq_norm_sq, he, one_pow, mul_one, f, ← div_eq_mul_inv] at h
  rw [wake_integral hp hR] at h
  unfold weight cross angular
  unfold Radial.V at h
  rw [h]
  ring

theorem directional (hp : 5/2 < p) (hm : Integrable (momentDensity p o w))
    (hρ : 0 < ρ) (hR : 0 < R) (he : ‖e‖ = 1) :
    let B := ρ^2 * scaleBound p (enstrophy w) (moment p o w) R
    ⟪e,globalImpulse ρ o w⟫_ℝ^2 ≤ B ∧
    (⟪e,globalImpulse ρ o w⟫_ℝ^2 = B ↔
      ∃ c, ⇑w =ᵐ[volume] profileAt p R c o e) := by
  have h := angular_value hp hR o he
  have hpos := (angular_positive hp hR).trans_eq h.symm
  have hcont : Continuous (fun x => cross e (x-o)) := by
    simp only [← CurlTests.crossB_apply]
    fun_prop
  obtain ⟨_,_,hb,hc⟩ := WeightedCS.weighted_cs (fun x => cross e (x-o)) w (weight p R o)
    (weight_pos p hR o) (measurable_weight _ _ _) hcont.aestronglyMeasurable
    (Lp.aestronglyMeasurable w) (Integrable.of_integral_ne_zero hpos.ne')
      (weight_integrable hm hR) hpos
  rw [h, weight_integral hm hR] at hb hc
  have heq : ρ^2 * scaleBound p (enstrophy w) (moment p o w) R =
      (ρ/2)^2 * (angular p R * (enstrophy w + moment p o w / R^(2*p))) := by
    unfold scaleBound angular
    ring
  dsimp only
  rw [heq, impulse_pairing (absolute hp hm), mul_pow]
  exact ⟨mul_le_mul_of_nonneg_left hb (sq_nonneg _),
    (mul_right_inj' (by positivity : (ρ/2)^2 ≠ 0)).trans hc⟩

theorem aligned (I : X) : ∃ e : X, ‖e‖ = 1 ∧ ⟪e,I⟫_ℝ = ‖I‖ := by
  by_cases h : I = 0
  · exact ⟨unitVec 0, by simp [unitVec], by simp [h]⟩
  have hn := norm_pos_iff.mpr h
  refine ⟨‖I‖⁻¹ • I, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hn.ne']
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp

theorem optimum_value (hp : 5/2 < p) (hm : Integrable (momentDensity p o w))
    (hw : w ≠ 0) (ρ : ℝ) :
    let R₀ := bestRadius p (enstrophy w) (moment p o w)
    0 < R₀ ∧ ρ^2 * scaleBound p (enstrophy w) (moment p o w) R₀ =
      sharp p ρ (enstrophy w) (moment p o w) ∧
    ∀ R : ℝ, 0 < R → sharp p ρ (enstrophy w) (moment p o w) ≤
      ρ^2 * scaleBound p (enstrophy w) (moment p o w) R := by
  have hz : 0 < enstrophy w := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hM := moment_positive hm hw
  obtain ⟨hr,hb⟩ := best_radius hp hz hM
  have hh : ρ^2 * scaleBound p (enstrophy w) (moment p o w)
      (bestRadius p (enstrophy w) (moment p o w)) =
      sharp p ρ (enstrophy w) (moment p o w) := by
    rw [hb, sharp, cpSq]
    ring
  exact ⟨hr, hh, fun R hR => hh ▸ mul_le_mul_of_nonneg_left (min_radius hp hz hM hR)
    (sq_nonneg ρ)⟩

theorem sharp_nonzero (hp : 5/2 < p) (hm : Integrable (momentDensity p o w))
    (hw : w ≠ 0) (hρ : 0 < ρ) :
    let B := sharp p ρ (enstrophy w) (moment p o w)
    ‖globalImpulse ρ o w‖^2 ≤ B ∧
      (‖globalImpulse ρ o w‖^2 = B ↔ ∃ (e : X) (R c : ℝ), ‖e‖ = 1 ∧ 0 < R ∧
        ⇑w =ᵐ[volume] profileAt p R c o e) := by
  obtain ⟨e,he,hai⟩ := aligned (globalImpulse ρ o w)
  obtain ⟨hr,hb,hmin⟩ := optimum_value hp hm hw ρ
  have hdir := directional hp hm hρ hr he
  dsimp only at hdir
  rw [hb,hai] at hdir
  refine ⟨hdir.1, fun h => ?_, ?_⟩
  · obtain ⟨c,hc⟩ := hdir.2.mp h
    exact ⟨e,_,c,he,hr,hc⟩
  · rintro ⟨b,r,c,he',hr',hc⟩
    apply le_antisymm hdir.1
    have hcs := abs_real_inner_le_norm b (globalImpulse ρ o w)
    rw [he',one_mul] at hcs
    have hl := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs] at hl
    rw [(directional hp hm hρ hr' he').2.mpr ⟨c,hc⟩] at hl
    exact (hmin r hr').trans hl

end Wake

end Vortex
end
