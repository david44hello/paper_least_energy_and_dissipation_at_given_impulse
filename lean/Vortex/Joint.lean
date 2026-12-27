-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Viscous
public import Vortex.Components
public import Vortex.Helicity

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

theorem confined_admissible {D : Region} {u w : Flow}
    (hu : HasVorticity u w) (hw : w ∈ D.inside) : u ∈ admissible D.set := by
  have h : exteriorTests D.set ≤ (ℝ ∙ u)ᗮ := by
    apply Submodule.span_le.mpr
    rintro g ⟨f,hf,hfc,hs,hg⟩
    change g ∈ (ℝ ∙ u)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, L2.inner_def]
    refine (integral_congr_ae (g := fun x => ⟪u x, curl f x⟫_ℝ) ?_).trans
      ((hu.2 f hf hfc).trans ?_)
    · filter_upwards [hg] with x hx
      rw [hx]
    · apply integral_eq_zero_of_ae
      have hz : agrees D.setᶜ w 0 := hw.2
      filter_upwards [hz] with x hx
      by_cases h : x ∈ D.set
      · have he : x ∉ tsupport f := fun hm => hs hm (subset_closure h)
        simp [image_eq_zero_of_notMem_tsupport he]
      · simp [hx h]
  exact ⟨hu.1, (Submodule.mem_orthogonal' _ _).mpr
    fun _ hg => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h hg)⟩

namespace Cutoff
variable {D : Region} (η : Cutoff D)

theorem linear_part {u w : Flow} (hu : HasVorticity u w)
    (hw : w ∈ D.inside) (o : X) (ρ : ℝ) :
    η.impulse o ρ u ∘ Sum.inl = Region.linearImpulse ρ (η.rotations o) w := by
  funext i
  exact η.impulse_vorticity hu hw o ρ (.inl i)

theorem inertia_monotone {E : Region} (ζ : Cutoff E) (h : D.set ⊆ E.set) (o : X) :
    (ζ.inertia o - η.inertia o).PosSemidef :=
  Region.inertia_mono h (η.linear_agrees o) (ζ.linear_agrees o)

theorem separated {κ : Type*} [Fintype κ] {E : κ → Region} (ζ : ∀ k, Cutoff (E k))
    (hsub : ∀ k, (E k).set ⊆ D.set)
    (hdis : Pairwise fun i k => Disjoint (E i).set (E k).set)
    (hloc : D.inside = ⨆ i, (E i).inside) (o : X) :
    η.inertia o = ∑ i, (ζ i).inertia o := by
  unfold inertia
  rw [Components.inertia_eq_sum hdis hloc]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv (j : Axis) : agrees (E i).set (η.rotations o j) (rot o j) := by
    filter_upwards [η.linear_agrees o j] with x hx h
    exact hx (hsub i h)
  have hw := (ζ i).linear_agrees o
  have hw' : ∀ j, agrees (E i).set ((ζ i).rotations o j) (rot (o+0) j) := by
    simpa only [add_zero, rotations] using hw
  exact (Region.rotations_shift (E i).gradients_inside hv hw').2.symm

/-- The rigid upper comparison and its exact equality condition as a
zero-normal-flux constraint on the rotational velocity. -/
theorem rigid_comparison (o : X) (a : Axis → ℝ) :
    let v := η.rotations o
    let J := η.inertia o
    J = gram ℝ v - gram ℝ (dropped D.inside v) ∧
    (gram ℝ v - J).PosSemidef ∧
    (a ⬝ᵥ (J *ᵥ a) = a ⬝ᵥ (gram ℝ v *ᵥ a) ↔ synth v a ∈ D.inside) :=
  ⟨subtract_gram D.inside _, gram_le_rigid D.inside _, no_loss_iff D.inside _ _⟩

theorem joint (hc : DivCurl) (hex : D.NoPeriods)
    (hd : D.LocalExact) (hb : D.Inversion) (o : X) {ρ μ : ℝ} (hρ : 0 < ρ)
    (hμ : 0 < μ) {u w : Flow} (hu : HasVorticity u w) (hw : w ∈ D.inside)
    (I L : Axis → ℝ) (hp : η.impulse o ρ u = Sum.elim I L) :
    max (2 * μ / ρ ^ 2 * form (η.virtual o ρ) (Sum.elim I L) * form (η.inertia o) I)
      (ρ * μ / 2 * |helicity u w| ^ 2) ≤ kinetic ρ u * dissipation μ w := by
  have hE := (η.theorem_one hc hex o hρ (Sum.elim I L)).2.2.2.2.2.1
    u (confined_admissible hu hw) hp
  have hI : Region.linearImpulse ρ (η.rotations o) w = I := by
    rw [← η.linear_part hu hw, hp]
    rfl
  have hJ := η.stokes_zhukovskii o hd hb hρ hμ I
  exact Helicity.joint_tradeoff hρ hμ (η.positive o hρ) hJ.1 hE.1 (hJ.2.2.2.2.2 w hw hI).1

end Cutoff

end Vortex
end
