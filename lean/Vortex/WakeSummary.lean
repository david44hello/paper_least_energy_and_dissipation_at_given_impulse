-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Realization
public import Vortex.MeanZero
public import Vortex.RateEq
public import Vortex.SheetAttainment

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Truncated MeasureCurl
namespace Wake
variable {ρ p μ R : ℝ} {o : X} {w u : Flow}

/-- Theorem 5(1) for positive density, real p > 5/2 and L² vorticity of finite moment of order 2p.
The inequality does not require a curl constraint. -/
theorem sharp_interpolation (hρ : 0 < ρ) (hp : 5/2 < p)
    (hm : Integrable (momentDensity p o w)) :
    let I := globalImpulse ρ o w
    let M := moment p o w
    let B := cpSq p * ρ^2 * (enstrophy w)^((2*p-5)/(2*p)) * M^(5/(2*p))
    Integrable (fun x => ‖x-o‖ * ‖w x‖) ∧
    Integrable (fun x => cross (x-o) (w x)) ∧
    ‖I‖^2 ≤ B ∧
    (‖I‖^2 = B ↔ ∃ (e : X) (r c : ℝ), ‖e‖ = 1 ∧ 0 < r ∧
      ⇑w =ᵐ[volume] profileAt p r c o e) ∧
    (w ∈ sol → (∫ x, w x) = 0 ∧ ∀ y : X, globalImpulse ρ y w = I) ∧
    Tendsto cpSq atTop (𝓝 (2 * π / 15)) := by
  obtain ⟨hi,hc,hb,he⟩ := interpolation hp hm hρ
  refine ⟨hi,hc,hb,he,fun hw => ?_,cpSq_limit⟩
  obtain ⟨h1,h2⟩ := first_moment hi
  exact ⟨MeanZero.integral_eq_zero hw h1 h2, fun y => MeanZero.globalImpulse_eq hw h1 h2 ρ y o⟩

/-- Theorem 5(2) for positive radius and density, given the two density properties and a solenoidal L² velocity with polar curl of finite weighted variation. -/
theorem truncated_law (hd : CompactDensity) (hs : ScalarDensity)
    (hρ : 0 < ρ) (hR : 0 < R) {m : Polar} (hm : finiteVariation m o)
    (hu : IsCurl m u) (hsol : u ∈ sol) :
    let p := eff ρ R o m
    Integrable (fun x => SphereTest.weight R (x-o) • cross (x-o) (m.dir x)) m.mass ∧
    p = (3*ρ/2) • (∫ x in Metric.ball o R, u x) ∧
    ‖p‖^2/(4*π*ρ*R^3) ≤ kinetic ρ u ∧
    (p = 0 → (kinetic ρ u = ‖p‖^2/(4*π*ρ*R^3) ↔ u = 0)) ∧
    (p ≠ 0 → (kinetic ρ u = ‖p‖^2/(4*π*ρ*R^3) ↔
      ∃ c : ℝ, 0 < c ∧ ⇑u =ᵐ[volume]
        fun x => c • SphereTest.sheet R (‖p‖⁻¹ • p) (x-o))) := by
  obtain ⟨he,hb,hz,hn⟩ := global_energy hd hs hρ hR hm hu hsol
  refine ⟨kernel_integrable hR hm,he,hb,hz,fun hp => (hn hp).trans ?_⟩
  have hc (c : ℝ) (b : X) : ⇑(c • field hR o b) =ᵐ[volume]
      fun x => c • SphereTest.sheet R b (x-o) := by
    filter_upwards [Lp.coeFn_smul c (field hR o b),representative hR o b] with x hx hy
    rw [hx,Pi.smul_apply,hy]
  constructor
  · rintro ⟨c,hc',heq⟩
    exact ⟨c,hc',heq.symm ▸ hc _ _⟩
  · rintro ⟨c,hc',heq⟩
    exact ⟨c,hc',Lp.ext (heq.trans (hc _ _).symm)⟩

end Wake

end Vortex
end
