-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.ImpulseLaw

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Region
variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Region}
  {P : Flow →ₗ[ℝ] (κ → ℝ)}

/-- The period map is prescribed on smooth exterior representatives only.
This avoids evaluating an equivalence class on a curve. -/
def Represents (D : Region) (P : Flow →ₗ[ℝ] (κ → ℝ)) (γ : κ → ℝ → X) : Prop :=
  ∀ (u : Flow) (f : X → X), agrees (closure D.set)ᶜ u f →
    ContDiffOn ℝ 1 f (closure D.set)ᶜ → ∀ i, P u i = lineIntegral (γ i) f

omit [Fintype κ] [DecidableEq κ] in
/-- Use the solenoidal projection to remove gradient contributions from
the arbitrary interior extension of an exterior field. -/
theorem period_lift (hc : DivCurl)
    (hg : ∀ g ∈ solᗮ, P g = 0) (b : Flow) (hb : b ∈ (exteriorTests D.set)ᗮ) :
    sol.starProjection b ∈ admissible D.set ∧ P (sol.starProjection b) = P b := by
  have hh := sol.sub_starProjection_mem_orthogonal b
  have he : b - sol.starProjection b ∈ (exteriorTests D.set)ᗮ :=
    Submodule.orthogonal_le (show exteriorTests D.set ≤ sol from
      fun _ hu => (D.test_in_outer hc hu).1) hh
  have hsub := (exteriorTests D.set)ᗮ.sub_mem hb he
  rw [sub_sub_cancel] at hsub
  have hp := hg _ hh
  rw [map_sub, sub_eq_zero] at hp
  exact ⟨⟨sol.starProjection_apply_mem _, hsub⟩, hp.symm⟩

/-- The only cycle data used below are the dual linking numbers, the
exterior regularity and the curl-free property of the loop fields. -/
theorem linked_basis (hc : DivCurl) (hex : D.ExactPeriods P)
    {γ α : κ → ℝ → X} (hr : D.Represents P γ) (hg : ∀ g ∈ solᗮ, P g = 0)
    (b : κ → Flow)
    (hb : ∀ i, b i ∈ (exteriorTests D.set)ᗮ)
    (ha : ∀ i, agrees (closure D.set)ᶜ (b i) (wire (α i)))
    (hs : ∀ i, ContDiffOn ℝ 1 (wire (α i)) (closure D.set)ᶜ)
    (hlink : ∀ i j, lineIntegral (γ j) (wire (α i)) = if j = i then 1 else 0) :
    let e := fun i => D.outer.starProjection (sol.starProjection (b i))
    (∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1) ∧
    (∀ u ∈ D.harmonic, synth e (P u) = u) ∧
    LinearIndependent ℝ e ∧ (gram ℝ e).PosDef ∧
    Module.finrank ℝ D.harmonic = Fintype.card κ ∧
    ∀ f : κ → Flow, (∀ k, f k ∈ D.harmonic ∧ P (f k) = Pi.single k 1) → f = e := by
  refine harmonic_basis hex (fun i => sol.starProjection (b i))
    (fun i => (period_lift hc hg _ (hb i)).1) ?_
  intro i
  rw [(period_lift hc hg _ (hb i)).2]
  ext j
  rw [hr _ _ (ha i) (hs i) j, hlink]
  simp [Pi.single_apply]

end Region

namespace Cutoff

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Region}
  {P : Flow →ₗ[ℝ] (κ → ℝ)} (η : Cutoff D)

theorem theorem_two (hc : DivCurl) (hex : D.ExactPeriods P)
    {e : κ → Flow} (he : ∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1)
    (o : X) {ρ : ℝ} (hρ : 0 < ρ) (p : Six → ℝ) (a : κ → ℝ) :
    let C : Matrix Six κ ℝ := of fun i j => η.impulse o ρ (e j) i
    let d := p - C *ᵥ a
    let u₀ := synth e a + leastField ρ (D.kirchhoff (η.tests o)) d
    let bound := ρ/2 * (a ⬝ᵥ (gram ℝ e *ᵥ a)) + form (η.virtual o ρ) d / 2
    u₀ ∈ admissible D.set ∧ P u₀ = a ∧ η.impulse o ρ u₀ = p ∧ kinetic ρ u₀ = bound ∧
    ∀ u ∈ admissible D.set, P u = a → η.impulse o ρ u = p →
      bound ≤ kinetic ρ u ∧ (kinetic ρ u = bound ↔ u = u₀) := by
  simp only [impulse_eq]
  exact Region.hodge_law hex he hρ (η.test_sol hc o)
    (D.lift_independent (η.test_agrees o)) p a

end Cutoff

end Vortex
end
