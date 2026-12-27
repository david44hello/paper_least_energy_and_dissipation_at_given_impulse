-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Circulation
public import Vortex.Neumann
public import Vortex.Solenoidal

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Solenoidal
namespace Region
variable {κ : Type} {D : Region} {P : Flow →ₗ[ℝ] (κ → ℝ)}

theorem period_characterization (hpot : D.PotentialExact)
    (hd : D.ExteriorDensity) (hp : D.VanishingPeriods P) : D.ExactPeriods P := by
  intro u
  constructor
  · intro hu
    have ha := D.potential_admissible div_curl hu
    exact ⟨ha,(hp u ha).mpr (hpot u hu)⟩
  · rintro ⟨ha,he⟩
    obtain ⟨φ,hφ⟩ := (hp _ ha).mp he
    have h1 : gradients ⊔ vanish D.setᶜ ≤ D.outerᗮ := by
      refine sup_le ?_ ?_
      · exact (Submodule.le_orthogonal_orthogonal gradients).trans
          (Submodule.orthogonal_le (show D.outer ≤ gradientsᗮ from inf_le_left))
      · exact fun _ h => (Submodule.mem_orthogonal _ _).mpr
          (fun _ hw => disjoint_inner hw.2 h)
    exact ⟨ha.1, Submodule.topologicalClosure_minimal _ h1 D.outer.isClosed_orthogonal (hd u φ hφ)⟩

theorem exterior_gram (hn : volume (frontier D.set) = 0) {u w : Flow}
    (hu : u ∈ D.harmonic) :
    ⟪u,w⟫_ℝ = ∫ x in (closure D.set)ᶜ, ⟪u x,w x⟫_ℝ := by
  rw [L2.inner_def, ← integral_indicator isClosed_closure.measurableSet.compl]
  apply integral_congr_ae
  have hz : agrees D.set u 0 := hu.2.2
  have hb : ∀ᵐ x ∂volume, x ∉ frontier D.set := by simpa [ae_iff] using hn
  filter_upwards [hz,hb] with x hx h
  by_cases he : x ∈ closure D.set
  · have hi : x ∈ D.set := by
      by_contra hnot
      exact h ⟨he,fun h' => hnot (interior_subset h')⟩
    simp [he,hx hi]
  · simp [he]

end Region

namespace Cutoff

variable {D : Region} (η : Cutoff D)

theorem neumann_any (hp : D.PotentialExact) (hn : volume (frontier D.set) = 0)
    (o : X) (i : Six) : ∃ φ, D.PotentialOn (D.kirchhoff (η.tests o) i) φ ∧
    D.Matched (Rigid.rigid o i) φ := by
  have hu := D.lift_mem (η.test_sol div_curl o i)
  obtain ⟨φ,he⟩ := hp _ hu
  exact ⟨φ,he,Region.neumann hn hu.1 (D.lift_agrees (η.test_agrees o i)) he⟩

theorem harmonic_core {κ : Type} [Fintype κ] {e : κ → Flow}
    (he : ∀ k, e k ∈ D.harmonic) (o : X) (a : κ → ℝ) (q : Six → ℝ) :
    agrees D.set (synth e a + synth (D.kirchhoff (η.tests o)) q)
      (fun x => WithLp.toLp 2 (q ∘ Sum.inl) +
        cross (WithLp.toLp 2 (q ∘ Sum.inr)) (x-o)) := by
  have hs : agrees D.set (synth e a) 0 :=
    (show synth e a ∈ D.harmonic from synth_mem he a).2.2
  have hh := synth_agrees (v := D.kirchhoff (η.tests o)) (f := Rigid.rigid o)
    (fun i => D.lift_agrees (η.test_agrees o i)) q
  filter_upwards [hs,hh,Lp.coeFn_add (synth e a) (synth (D.kirchhoff (η.tests o)) q)]
    with x hx hv hsum h
  rw [hsum, Pi.add_apply,hx h,hv h,Rigid.rigid_synth,Pi.zero_apply,zero_add]

/-- Construction from dual loop fields and sharp constrained minimization,
with no harmonic basis assumed at the entry point. -/
theorem linked_energy {κ : Type} [Fintype κ] [DecidableEq κ]
    {γ α : κ → ℝ → X} {P : Flow →ₗ[ℝ] (κ → ℝ)}
    (hpot : D.PotentialExact) (hd : D.ExteriorDensity) (hp : D.VanishingPeriods P)
    (hr : D.Represents P γ) (hage : ∀ g ∈ solᗮ, P g = 0)
    (b : κ → Flow) (hb : ∀ i, b i ∈ (exteriorTests D.set)ᗮ)
    (ha : ∀ i, agrees (closure D.set)ᶜ (b i) (wire (α i)))
    (hs : ∀ i, ContDiffOn ℝ 1 (wire (α i)) (closure D.set)ᶜ)
    (hlink : ∀ i j, lineIntegral (γ j) (wire (α i)) = if j = i then 1 else 0)
    (o : X) {ρ : ℝ} (hρ : 0 < ρ) (p : Six → ℝ) (a : κ → ℝ) :
    let e := fun i => D.outer.starProjection (sol.starProjection (b i))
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
  have hex := Region.period_characterization hpot hd hp
  obtain ⟨he,_,_,hG,hk,_⟩ := Region.linked_basis div_curl hex hr hage b hb ha hs hlink
  exact ⟨hG,hk,η.harmonic_core (fun i => (he i).1) _ _ _,
    η.theorem_two div_curl hex he o hρ p a⟩

end Cutoff

end Vortex
end
