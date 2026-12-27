-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.LocalExact
public import Vortex.Viscous
public import Vortex.Energy
public import Vortex.WakeSummary

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix

namespace Vortex.Cutoff

variable {D : Region} (η : Cutoff D)

/-- The three-mode minimum and equality criterion in the vorticity space.
Inversion of curl is needed only to pass to a velocity. -/
theorem linear_vorticity (o : X) {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (I : Axis → ℝ) :
    let J := η.inertia o
    let w₀ := (2/ρ) • D.optimum (η.rotations o) I
    let bound := 4*μ/ρ^2 * form J I
    J.PosDef ∧ w₀ ∈ D.inside ∧ Region.linearImpulse ρ (η.rotations o) w₀ = I ∧
    dissipation μ w₀ = bound ∧
    ∀ w ∈ D.inside, Region.linearImpulse ρ (η.rotations o) w = I →
      bound ≤ dissipation μ w ∧ (dissipation μ w = bound ↔ w = w₀) :=
  Region.linear_kinematic (Region.rot_independent D.local_exact (η.linear_agrees o)) hρ hμ I

/-- The six-mode minimum for vorticity moments. The physical target is
the pair of impulses rescaled by 2/ρ and 3/ρ. -/
theorem joint_vorticity (o : X) {μ : ℝ} (hμ : 0 < μ) (q : Six → ℝ) :
    let G := η.coupled o
    let w₀ := D.optimum (η.modeTests o) q
    G.PosDef ∧ w₀ ∈ D.inside ∧ moments 1 (η.modeTests o) w₀ = q ∧
    dissipation μ w₀ = μ * form G q ∧
    ∀ w ∈ D.inside, moments 1 (η.modeTests o) w = q →
      μ * form G q ≤ dissipation μ w ∧ (dissipation μ w = μ * form G q ↔ w = w₀) :=
  Region.kinematic (Region.modes_independent D.local_exact (η.mode_agrees o)) hμ q

end Vortex.Cutoff

namespace Vortex

/-- Nonzero data in the unit ball. The two witnesses concern distinct
problems. Both exist for every nonzero pair without any analytic input. -/
theorem unit_witnesses :
    ∃ η : Cutoff unitBall, ∀ q : Six → ℝ, q ≠ 0 →
      (∃ u ∈ admissible unitBall.set, η.impulse 0 1 u = q ∧ 0 < kinetic 1 u) ∧
      (∃ w ∈ unitBall.inside, moments 1 (η.modeTests 0) w = q ∧
        0 < dissipation 1 w ∧ ∀ z ∈ unitBall.inside, moments 1 (η.modeTests 0) z = q →
          dissipation 1 w ≤ dissipation 1 z ∧ (dissipation 1 z = dissipation 1 w ↔ z = w)) := by
  obtain ⟨η⟩ := unitBall.has_cutoff
  refine ⟨η,fun q hq => ?_⟩
  obtain ⟨u,hu,hi,_,he,_⟩ := η.nonzero_field 0 one_pos hq
  obtain ⟨hg,hw,hp,hc,hmin⟩ := η.joint_vorticity 0 one_pos q
  refine ⟨⟨u,hu,hi,he⟩,⟨_,hw,hp,?_,?_⟩⟩
  · rw [hc,one_mul]
    simpa only [form,star_trivial] using hg.inv.dotProduct_mulVec_pos hq
  · rw [hc]
    exact hmin

end Vortex
end
