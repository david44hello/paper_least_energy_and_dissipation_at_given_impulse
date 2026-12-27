-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Global
public import Vortex.Stroke

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Wake
variable {p ρ μ R : ℝ} {o : X} {w : Flow}

/-- The global interpolation inequality for all finite weighted moments.
No solenoidality is needed for the inequality or for rigidity. -/
theorem interpolation (hp : 5/2 < p) (hm : Integrable (momentDensity p o w))
    (hρ : 0 < ρ) :
    let B := sharp p ρ (enstrophy w) (moment p o w)
    Integrable (fun x => ‖x-o‖ * ‖w x‖) ∧
    Integrable (fun x => cross (x-o) (w x)) ∧
    ‖globalImpulse ρ o w‖^2 ≤ B ∧
      (‖globalImpulse ρ o w‖^2 = B ↔ ∃ (e : X) (R c : ℝ), ‖e‖ = 1 ∧ 0 < R ∧
        ⇑w =ᵐ[volume] profileAt p R c o e) := by
  refine ⟨absolute hp hm, cross_mem (absolute hp hm), ?_⟩
  by_cases hw : w = 0
  · subst w
    have hz : globalImpulse ρ o 0 = 0 := by
      have h : (∫ x, cross (x-o) ((0 : Flow) x)) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero X 2 (volume : Measure X)] with x hx
        simp [cross]
      rw [globalImpulse, h, smul_zero]
    have he : 0 < (2*p-5)/(2*p) := div_pos (by linarith) (by linarith)
    have hb : sharp p ρ (enstrophy 0) (moment p o 0) = 0 := by
      simp [sharp, enstrophy, Real.zero_rpow he.ne']
    rw [hb,hz,norm_zero]
    refine ⟨by norm_num, iff_of_true (by norm_num) ⟨unitVec 0,1,0,by simp [unitVec],one_pos,?_⟩⟩
    filter_upwards [Lp.coeFn_zero X 2 (volume : Measure X)] with x hx
    simp [profileAt]
  exact sharp_nonzero hp hm hw hρ

theorem rate (hp : 5/2 < p) (hm : Integrable (momentDensity p o w))
    (hρ : 0 < ρ) (hμ : 0 < μ) :
    μ * Stroke.Dp p (cpSq p) ρ ‖globalImpulse ρ o w‖ (moment p o w) ≤ dissipation μ w := by
  have hn : 0 ≤ moment p o w :=
    integral_nonneg fun _ => by unfold momentDensity; positivity
  have hw : 0 ≤ enstrophy w := sq_nonneg _
  have h := (interpolation hp hm hρ).2.2.1
  rw [← abs_of_nonneg (norm_nonneg (globalImpulse ρ o w))] at h
  exact mul_le_mul_of_nonneg_left
    ((Stroke.global_wake_iff_Dp hp (cpSq_pos hp) hρ hn hw).mp h).2 hμ.le

end Wake

end Vortex
end
