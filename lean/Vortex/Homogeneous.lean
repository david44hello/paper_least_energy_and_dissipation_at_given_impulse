-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.SharpBall

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter Metric
open scoped Topology ContDiff

namespace Vortex
namespace Strain

/-- A point in the homogeneous solenoidal H¹ completion, represented by
its gradient. No velocity norm is included in this closure. -/
def Homogeneous (G : DerivTensor) : Prop :=
  ∃ (f : ℕ → X → X) (hf : ∀ n, ContDiff ℝ ∞ (f n))
      (hc : ∀ n, HasCompactSupport (f n)),
    (∀ n x, Swirl.div (f n) x = 0) ∧
    ∀ i j, Tendsto (fun n => gradientL2 (hf n) (hc n) i j) atTop (𝓝 (G i j))

variable {G : DerivTensor}

theorem Homogeneous.curl_properties (h : Homogeneous G) :
    Approximable (tensorCurl G) G ∧ tensorCurl G ∈ sol := by
  obtain ⟨f,hf,hc,hd,hG⟩ := h
  have hl := tendsto_curlL2 hf hc hG
  refine ⟨⟨f,hf,hc,hd,hG,hl⟩,gradients.isClosed_orthogonal.mem_of_tendsto hl ?_⟩
  exact Eventually.of_forall fun n =>
    Solenoidal.div_curl _ (hf n) (hc n) _ ((curl_mem (hf n) (hc n)).coeFn_toLp)

theorem Homogeneous.confined (h : Homogeneous G) {D : Region}
    (hn : volume (frontier D.set) = 0)
    (hz : agrees (closure D.set)ᶜ (tensorCurl G) 0) :
    tensorCurl G ∈ D.inside := by
  refine ⟨h.curl_properties.2,?_⟩
  change agrees D.setᶜ (tensorCurl G) 0
  have hb : ∀ᵐ x ∂volume, x ∉ frontier D.set := by simpa [ae_iff] using hn
  filter_upwards [hz,hb] with x hx hbd hout
  exact hx fun hcl => hbd ⟨hcl,fun hi => hout (interior_subset hi)⟩

end Strain

namespace Cutoff
open Strain

variable {D : Region} (η : Cutoff D) {ρ μ R : ℝ} {o : X} {G : DerivTensor}

/-- The strain inequality on the homogeneous closure for confined curl.
It uses convergence only of gradients, even for a disconnected region. -/
theorem homogeneous_floor (hρ : 0 < ρ) (hμ : 0 < μ) (hG : Homogeneous G)
    (hn : volume (frontier D.set) = 0)
    (hz : agrees (closure D.set)ᶜ (tensorCurl G) 0) (o : X)
    (I : Axis → ℝ) (hI : Region.linearImpulse ρ (η.rotations o) (tensorCurl G) = I) :
    let B := 4*μ/ρ^2 * form (η.inertia o) I
    B ≤ strainCost μ G ∧ (strainCost μ G = B ↔
      tensorCurl G = (2/ρ) • D.optimum (η.rotations o) I) := by
  dsimp only
  rw [strainCost_eq_dissipation μ hG.curl_properties.1]
  exact (η.linear_vorticity o hρ hμ I).2.2.2.2 _ (hG.confined hn hz) hI

/-- The sharp ball bound on the homogeneous gradient-norm completion.
The equality criterion identifies the curl almost everywhere. -/
theorem homogeneous_hill (he : D.set = ball o R) (hr : 0 < R)
    (hρ : 0 < ρ) (hμ : 0 < μ) (hG : Homogeneous G)
    (hz : agrees (closure D.set)ᶜ (tensorCurl G) 0)
    (I : X) (hI : Region.linearImpulse ρ (η.rotations o) (tensorCurl G) = I.ofLp) :
    let B := 15*μ*‖I‖^2/(2*π*ρ^2*R^5)
    B ≤ strainCost μ G ∧ (strainCost μ G = B ↔
      ⇑(tensorCurl G) =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I.ofLp)) := by
  have hn : volume (frontier D.set) = 0 := by
    rw [he,frontier_ball o hr.ne']
    exact Measure.addHaar_sphere_of_ne_zero (volume : Measure X) o hr.ne'
  have h := (η.hill_vorticity he hr hρ hμ I.ofLp).2 _ (hG.confined hn hz) hI
  dsimp only
  rw [strainCost_eq_dissipation μ hG.curl_properties.1]
  rwa [Swirl.dotProduct_self_eq_norm_sq] at h

end Cutoff
end Vortex
end
