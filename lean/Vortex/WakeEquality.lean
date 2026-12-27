-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.WakeAttainer
public import Vortex.WakeDivergence
public import Vortex.Regularity

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Wake
open scoped ContDiff

theorem translated_regular {p R : ℝ} (hp : 5/2 < p) (hR : 0 < R)
    (c : ℝ) (o b : X) : ContDiff ℝ (⌊2*p⌋₊ : ℕ) (profileAt p R c o b) := by
  exact (wake_regular hp hR c b).comp (contDiff_id.sub (contDiff_const (c := o)))

theorem translated_smooth (n : ℕ) {R : ℝ} (hR : 0 < R) (c : ℝ) (o b : X) :
    ContDiff ℝ ∞ (profileAt n R c o b) := by
  exact (wake_smooth_integer n R c hR b).comp (contDiff_id.sub (contDiff_const (c := o)))

/-- The sharp constant is attained by a globally divergence-free vorticity
of nonzero impulse, for every allowed length scale and direction. -/
theorem sharpness {ρ p R c : ℝ} {e : X} (hρ : 0 < ρ) (hp : 5/2 < p)
    (hR : 0 < R) (o : X) (he : ‖e‖ = 1) (hc : c ≠ 0) :
    ∃ w ∈ sol, ⇑w =ᵐ[volume] profileAt p R c o e ∧
      ContDiff ℝ (⌊2*p⌋₊ : ℕ) (profileAt p R c o e) ∧
      (∀ x, WakeDivergence.div (profileAt p R c o e) x = 0) ∧
      w ≠ 0 ∧ Integrable (momentDensity p o w) ∧ globalImpulse ρ o w ≠ 0 ∧
      ‖globalImpulse ρ o w‖^2 = sharp p ρ (enstrophy w) (moment p o w) := by
  obtain ⟨w,hw,hne,hm,hi,heq⟩ :=
    WakeAttainer.exists_attainer_with_impulse hρ hp hR o he hc
  exact ⟨w, WakeDivergence.profileAt_mem_sol hp hR hw, hw, translated_regular hp hR c o e,
    WakeDivergence.div_profileAt hp hR c o e, hne, hm, hi, heq⟩

end Wake

end Vortex
end
