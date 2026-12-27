-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.ACmeasure
public import Vortex.WakeEquality

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Wake

theorem first_moment {o : X} {w : Flow}
    (h : Integrable (fun x => ‖x-o‖ * ‖w x‖)) :
    Integrable (fun x => ‖w x‖) ∧ Integrable (fun x => ‖x‖ * ‖w x‖) := by
  have hlocal : IntegrableOn (fun x => ‖w x‖) (Metric.ball o 1) :=
    (integrableOn_Lp_of_measure_ne_top w (by norm_num) measure_ball_lt_top.ne).norm
  have hi : Integrable (fun x => ‖w x‖) := by
    have hb := (integrable_indicator_iff measurableSet_ball).mpr hlocal
    apply (hb.add h).mono' (Lp.aestronglyMeasurable w).norm
    refine ae_of_all _ fun x => ?_
    rw [norm_norm,Pi.add_apply]
    by_cases hx : x ∈ Metric.ball o 1
    · rw [Set.indicator_of_mem hx]
      exact le_add_of_nonneg_right (by positivity)
    · rw [Set.indicator_of_notMem hx, zero_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (by simpa [Metric.mem_ball,dist_eq_norm] using hx)
  refine ⟨hi,(h.add (hi.const_mul ‖o‖)).mono'
    (continuous_norm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w).norm) ?_⟩
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using norm_add_le (x-o) o : ‖x‖ ≤ ‖x-o‖ + ‖o‖) (norm_nonneg _)

theorem realizes_profile (hb : Inversion)
    {ρ p R c : ℝ} {b : X} (hρ : 0 < ρ) (hp : 5/2 < p)
    (hR : 0 < R) (o : X) (he : ‖b‖ = 1) (hc : c ≠ 0) :
    ∃ w ∈ sol, ⇑w =ᵐ[volume] profileAt p R c o b ∧
      (∃! u : Flow, HasVorticity u w) ∧ Integrable (momentDensity p o w) ∧
      globalImpulse ρ o w ≠ 0 ∧
      ‖globalImpulse ρ o w‖^2 = sharp p ρ (enstrophy w) (moment p o w) := by
  obtain ⟨w,hw,ha,_,_,_,hm,hi,heq⟩ := sharpness hρ hp hR o he hc
  obtain ⟨hl,hx⟩ := first_moment (absolute hp hm)
  exact ⟨w,hw,ha,hb _ hw hl hx,hm,hi,heq⟩

theorem weighted_measure {p : ℝ} {o : X} {u w : Flow} (hu : HasVorticity u w)
    (hp : 5/2 < p) (hm : Integrable (momentDensity p o w)) :
    ∃ m : MeasureCurl.Polar, MeasureCurl.IsCurl m u ∧
      ∀ o : X, Truncated.finiteVariation m o :=
  ACmeasure.exists_polar hu (first_moment (absolute hp hm)).1

end Wake

end Vortex
end
