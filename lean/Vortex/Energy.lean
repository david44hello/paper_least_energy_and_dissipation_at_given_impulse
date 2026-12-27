-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Solenoidal
public import Vortex.Neumann
public import Vortex.BlockValues

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Solenoidal
namespace Cutoff
variable {D : Region} (η : Cutoff D)

/-- All nonzero impulse data are realized at positive energy, even without
a topology or regularity assumption on the boundary. -/
theorem nonzero_field (o : X) {ρ : ℝ} (hρ : 0 < ρ) {p : Six → ℝ} (hp : p ≠ 0) :
    ∃ u ∈ admissible D.set, η.impulse o ρ u = p ∧ u ∈ D.potential ∧
      0 < kinetic ρ u ∧ kinetic ρ u = form (η.virtual o ρ) p / 2 := by
  obtain ⟨hm,hu,hi,he,_⟩ := D.energy_law hρ (η.test_sol div_curl o)
    (D.lift_independent (η.test_agrees o)) p
  refine ⟨_,D.potential_admissible div_curl hu, (η.impulse_eq o ρ _).trans hi, hu, ?_, he⟩
  rw [he]
  have hx := hm.inv.dotProduct_mulVec_pos hp
  rw [star_trivial] at hx
  exact half_pos hx

/-- Theorem 1. The two exterior analytic inputs are exactness with decay
and Sobolev density. The boundary is volume null. -/
theorem energy (hex : D.ExteriorExact) (hd : D.ExteriorDensity)
    (hn : volume (frontier D.set) = 0) (o : X) {ρ : ℝ} (hρ : 0 < ρ)
    (p : Six → ℝ) :
    let k := D.kirchhoff (η.tests o)
    let M := η.virtual o ρ
    let u₀ := synth k (M⁻¹ *ᵥ p)
    (∀ i, ∃ φ, D.PotentialOn (k i) φ ∧ D.Matched (Rigid.rigid o i) φ) ∧
    M = tensor ρ (fun i => D.core (k i)) + tensor ρ (fun i => k i - D.core (k i)) ∧
    M.PosDef ∧ u₀ ∈ D.potential ∧ u₀ ∈ admissible D.set ∧ η.impulse o ρ u₀ = p ∧
    kinetic ρ u₀ = form M p / 2 ∧
    (∀ u ∈ admissible D.set, η.impulse o ρ u = p →
      form M p / 2 ≤ kinetic ρ u ∧ (kinetic ρ u = form M p / 2 ↔ u = u₀)) ∧
    agrees D.set u₀ (fun x => WithLp.toLp 2 ((M⁻¹ *ᵥ p) ∘ Sum.inl) +
      cross (WithLp.toLp 2 ((M⁻¹ *ᵥ p) ∘ Sum.inr)) (x-o)) :=
  ⟨Region.neumann_lift div_curl hex hn η o, D.body_plus_added _ _,
    η.theorem_one div_curl (Region.no_periods hex hd) o hρ p⟩

/-- Theorem 1, change of origin and domain comparison. -/
theorem covariance (hex : D.ExteriorExact) (hd : D.ExteriorDensity)
    (o a : X) {ρ : ℝ} (hρ : 0 < ρ) {u : Flow} (hu : u ∈ admissible D.set)
    {I L : Axis → ℝ} (hp : η.impulse o ρ u = Sum.elim I L) :
    let S := Covariance.shear a.ofLp 1
    (∀ (E : Region) (ζ : Cutoff E), D.set ⊆ E.set →
      (ζ.virtual o ρ - η.virtual o ρ).PosSemidef) ∧
    η.impulse (o+a) ρ u = Sum.elim I (L - a.ofLp ⨯₃ I) ∧
    η.virtual (o+a) ρ = S * η.virtual o ρ * Sᵀ ∧
    form (η.virtual (o+a) ρ) (η.impulse (o+a) ρ u) =
      form (η.virtual o ρ) (η.impulse o ρ u) :=
  ⟨fun _ ζ h => η.monotone ζ div_curl h o hρ, η.shift div_curl (Region.no_periods hex hd)
    o a ρ hu hp⟩

/-- Corollary 1 on a ball, using the classical mass blocks for the sphere. -/
theorem sphere_energy (hex : D.ExteriorExact) (hd : D.ExteriorDensity)
    (o : X) {ρ R : ℝ} (hρ : 0 < ρ) (hr : 0 < R)
    (hMass : η.virtual o ρ = BlockValues.diag (2*π*ρ*R^3) (8*π*ρ*R^5/15))
    (I L : Axis → ℝ) :
    let bound := (I ⬝ᵥ I) / (4*π*ρ*R^3) + 15 * (L ⬝ᵥ L) / (16*π*ρ*R^5)
    let u₀ := synth (D.kirchhoff (η.tests o)) (Sum.elim ((2*π*ρ*R^3)⁻¹ • I)
      ((8*π*ρ*R^5/15)⁻¹ • L))
    u₀ ∈ admissible D.set ∧ η.impulse o ρ u₀ = Sum.elim I L ∧ kinetic ρ u₀ = bound ∧
    ∀ u ∈ admissible D.set, η.impulse o ρ u = Sum.elim I L →
      bound ≤ kinetic ρ u ∧ (kinetic ρ u = bound ↔ u = u₀) := by
  have hh := η.theorem_one div_curl (Region.no_periods hex hd) o hρ (Sum.elim I L)
  dsimp only at hh
  rw [hMass, BlockValues.kinetic_form ρ R hρ hr,
    BlockValues.diag_solve _ _ (by positivity) (by positivity)] at hh
  exact ⟨hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1⟩

end Cutoff

end Vortex
end
