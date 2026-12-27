-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Chains
public import Vortex.HillData
public import Vortex.BallFinal
public import Vortex.LocalExact

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex
open MeasureCurl Metric SwirlProfile

namespace Cutoff
variable {D : Region} (η : Cutoff D)

theorem chain_minimum {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {P : Flow →ₗ[ℝ] (κ → ℝ)} {cycles : κ → ℝ → X}
    (hp : D.PotentialExact) (hd : D.ExteriorDensity)
    (hx : D.VanishingPeriods P) (hw : D.Weyl) (hg : D.GradientOn)
    (hr : D.PeriodsOn P cycles) (hγ : ∀ j, D.ExteriorLoop (cycles j))
    (α : ι → ℝ → X) (b : ι → Flow) (A : κ → ι → ℤ)
    (hb : ∀ i, b i ∈ (exteriorTests D.set)ᗮ)
    (ha : ∀ i, agrees (closure D.set)ᶜ (b i) (wire (α i)))
    (hs : ∀ i, ContDiffOn ℝ 1 (wire (α i)) (closure D.set)ᶜ)
    (hlink : ∀ k j, (∑ i, (A k i : ℝ) * lineIntegral (cycles j) (wire (α i))) =
      if j = k then 1 else 0)
    (o : X) {ρ : ℝ} (hρ : 0 < ρ) (p : Six → ℝ) (a : κ → ℝ) :
    let B := fun k => synth (fun i => sol.starProjection (b i)) (fun i => (A k i : ℝ))
    let e := fun k => D.outer.starProjection (B k)
    let C : Matrix Six κ ℝ := of fun i j => η.impulse o ρ (e j) i
    let d := p - C *ᵥ a
    let q := (η.virtual o ρ)⁻¹ *ᵥ d
    let u₀ := synth e a + synth (D.kirchhoff (η.tests o)) q
    let bound := ρ/2 * (a ⬝ᵥ (gram ℝ e *ᵥ a)) + form (η.virtual o ρ) d / 2
    (gram ℝ e).PosDef ∧ Module.finrank ℝ D.harmonic = Fintype.card κ ∧
    agrees D.set u₀ (fun x => WithLp.toLp 2 (q ∘ Sum.inl) +
      cross (WithLp.toLp 2 (q ∘ Sum.inr)) (x-o)) ∧
    u₀ ∈ admissible D.set ∧ P u₀ = a ∧ η.impulse o ρ u₀ = p ∧ kinetic ρ u₀ = bound ∧
    ∀ u ∈ admissible D.set, P u = a → η.impulse o ρ u = p →
      bound ≤ kinetic ρ u ∧ (kinetic ρ u = bound ↔ u = u₀) := by
  have hex := Region.period_characterization hp hd hx
  obtain ⟨he,_,_,hG,hk,_⟩ := Region.chain_basis hp hd hx hw hg hr hγ α b A hb ha hs hlink
  exact ⟨hG,hk,η.harmonic_core (fun i => (he i).1) _ _ _,
    η.theorem_two Solenoidal.div_curl hex he o hρ p a⟩

theorem least_dissipation (o : X) (hb : D.Inversion)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (I : Axis → ℝ) :
    let J := η.inertia o
    let w₀ := (2/ρ) • D.optimum (η.rotations o) I
    let bound := 4*μ/ρ^2 * form J I
    J.PosDef ∧ w₀ ∈ D.inside ∧ Region.linearImpulse ρ (η.rotations o) w₀ = I ∧
    (∃! u : Flow, HasVorticity u w₀) ∧ dissipation μ w₀ = bound ∧
    ∀ w ∈ D.inside, Region.linearImpulse ρ (η.rotations o) w = I →
      bound ≤ dissipation μ w ∧ (dissipation μ w = bound ↔ w = w₀) :=
  η.stokes_zhukovskii o D.local_exact hb hρ hμ I

theorem least_coupled (o : X) (hb : D.Inversion)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (I L : Axis → ℝ) :
    let q := Sum.elim ((2/ρ) • I) ((3/ρ) • L)
    let G := η.coupled o
    let w₀ := D.optimum (η.modeTests o) q
    G.PosDef ∧ w₀ ∈ D.inside ∧
    (∃! u : Flow, HasVorticity u w₀) ∧
    (∀ u, HasVorticity u w₀ → η.impulse o ρ u = Sum.elim I L) ∧
    dissipation μ w₀ = μ * form G q ∧
    ∀ u w, HasVorticity u w → w ∈ D.inside → η.impulse o ρ u = Sum.elim I L →
      μ * form G q ≤ dissipation μ w ∧
      (dissipation μ w = μ * form G q ↔ w = w₀) :=
  η.coupled_law o D.local_exact hb hρ hμ I L

variable {R ρ μ : ℝ} {o : X}

theorem hill_minimum (hd : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hb : D.Inversion) (hρ : 0 < ρ) (hμ : 0 < μ) (I : Axis → ℝ) :
    let P := Region.linearImpulse ρ (η.rotations o)
    let B := 15*μ*(I ⬝ᵥ I)/(2*π*ρ^2*R^5)
    let w₀ := (2/ρ) • D.optimum (η.rotations o) I
    w₀ ∈ D.inside ∧ P w₀ = I ∧
    ⇑w₀ =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I) ∧
    (∃! u : Flow, HasVorticity u w₀) ∧ dissipation μ w₀ = B ∧
    ∀ w ∈ D.inside, P w = I → B ≤ dissipation μ w ∧
      (dissipation μ w = B ↔ ⇑w =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I)) :=
  η.hill hd hr hg D.local_exact hb hρ hμ I

theorem swirling_minimum (hd : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hb : D.Inversion) (hm : CompactDensity) (hs : ScalarDensity)
    (hρ : 0 < ρ) (hμ : 0 < μ) (I L : X) :
    let p := Sum.elim I.ofLp L.ofLp
    let B := 15*μ*(I.ofLp ⬝ᵥ I.ofLp)/(2*π*ρ^2*R^5) +
      525*μ*(L.ofLp ⬝ᵥ L.ofLp)/(8*π*ρ^2*R^7)
    ∃ vH wH : Flow, HillData R ρ o I vH wH ∧
      η.impulse o ρ vH = Sum.elim I.ofLp 0 ∧
      kinetic ρ vH = (10/7) * (‖I‖^2/(4*π*ρ*R^3)) ∧
      ∃ vS : Flow, ⇑vS =ᵐ[volume] extension R ρ o L ∧
      ∃ w ∈ D.inside, HasVorticity (vH+vS) w ∧ η.impulse o ρ (vH+vS) = p ∧
        dissipation μ w = B ∧
        kinetic ρ (vH+vS) = 5*‖I‖^2/(14*π*ρ*R^3) + 35*‖L‖^2/(24*π*ρ*R^5) ∧
        helicity (vH+vS) w = 15*⟪I,L⟫_ℝ/(2*π*ρ^2*R^5) ∧
        (∃ (K : NNReal) (g : X → X), LipschitzWith K g ∧ ⇑(vH+vS) =ᵐ[volume] g) ∧
        ∀ u w', HasVorticity u w' → w' ∈ D.inside → η.impulse o ρ u = p →
          B ≤ dissipation μ w' ∧ (dissipation μ w' = B ↔ u = vH + vS) := by
  have hh := ClassicalHill.data η hd hr hg hm hs hρ I
  exact ⟨_,_,hh,(η.hill_impulse hd hr hg D.local_exact hb hm hρ hh).2,hh.energy_ratio,
    SwirlProfile.optimizer η hd hr hg D.local_exact hb hm hρ hμ hh L⟩

end Cutoff
end Vortex
end
