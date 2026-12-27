-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Axisymmetry
public import Vortex.BallModes

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Cutoff
open SmoothAxis
open scoped ContDiff

variable {D : Region} (η : Cutoff D) {o a : X}

theorem synth_rot_rep (o : X) (q : Axis → ℝ) :
    ⇑(synth (η.rotations o) q) =ᵐ[volume] D.set.indicator
      (fun x => cross (WithLp.toLp 2 q) (x-o)) := by
  have hi := synth_agrees (v := η.rotations o) (η.linear_agrees o) q
  have hz : agrees D.setᶜ (synth (η.rotations o) q) 0 :=
    synth_mem (S := vanish D.setᶜ) (v := η.rotations o)
      (fun i => η.mode_supported o (.inl i)) q
  filter_upwards [hi,hz] with x h k
  by_cases hx : x ∈ D.set
  · rw [h hx, Set.indicator_of_mem hx,synth_rot]
  · rw [k hx, Set.indicator_of_notMem hx]
    rfl

theorem flux_iff (o a : X) :
    synth (η.rotations o) a.ofLp ∈ D.inside ↔
      ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x in D.set, ⟪cross a (x-o), grad φ x⟫_ℝ) = 0 := by
  let w := synth (η.rotations o) a.ofLp
  have hw : w ∈ vanish D.setᶜ :=
    synth_mem (S := vanish D.setᶜ) (v := η.rotations o)
      (fun i => η.mode_supported o (.inl i)) _
  have he (φ : X → ℝ) (g : Flow) (hg : ⇑g =ᵐ[volume] grad φ) :
      ⟪w,g⟫_ℝ = ∫ x in D.set, ⟪cross a (x-o), grad φ x⟫_ℝ := by
    rw [L2.inner_def, ← integral_indicator D.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [η.synth_rot_rep o a.ofLp,hg] with x hx hv
    change ⟪synth (η.rotations o) a.ofLp x, g x⟫_ℝ = _
    by_cases h : x ∈ D.set <;> simp [hx,hv,h]
  constructor
  · intro h φ hf hc
    let g := (Region.grad_mem hf hc).toLp _
    have hg : ⇑g =ᵐ[volume] grad φ := MemLp.coeFn_toLp _
    rw [← he φ g hg]
    exact Submodule.inner_left_of_mem_orthogonal (show g ∈ gradients from
      Submodule.subset_span ⟨_,hf,hc,hg⟩) h.1
  · intro h
    have hg : gradients ≤ (ℝ ∙ w)ᗮ := by
      apply Submodule.span_le.mpr
      rintro g ⟨φ,hf,hc,heq⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        ((he φ g heq).trans (h φ hf hc))
    exact ⟨(Submodule.mem_orthogonal' gradients w).mpr fun _ h' =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hg h'),hw⟩

/-- Equality of directional inertia is equivalent to invariance of every
component under the same rotation action. -/
theorem axisymmetry {κ : Type*} (E : κ → Region) (hu : D.set = ⋃ i, (E i).set)
    (hdis : Pairwise fun i j => Disjoint (E i).set (E j).set)
    (hr : interior (closure D.set) = D.set) {R : ℝ → X → X}
    (hR : Rotation a o R) (ho : ∀ t, IsOpenMap (R t))
    (hi : ∀ t x, R (-t) (R t x) = x) (hc : ∀ x, Continuous fun t => R t x) :
    a.ofLp ⬝ᵥ (η.inertia o *ᵥ a.ofLp) =
      a.ofLp ⬝ᵥ (gram ℝ (η.rotations o) *ᵥ a.ofLp) ↔
      ∀ i t x, x ∈ (E i).set → R t x ∈ (E i).set := by
  exact (η.rigid_comparison o a.ofLp).2.2.trans ((η.flux_iff o a).trans
    ((invariant_iff_zeroFlux D hR).symm.trans ((test_iff hR hr ho hi).trans
      (components E hu hdis hR hc))))

theorem additivity {κ : Type*} [Fintype κ] (E : κ → Region) (ζ : ∀ k, Cutoff (E k))
    (hu : D.set = ⋃ i, (E i).set)
    (hd : Pairwise fun i j => Disjoint (closure (E i).set) (closure (E j).set))
    (o : X) : η.inertia o = ∑ i, (ζ i).inertia o :=
  η.separated ζ (fun i => by rw [hu]; exact Set.subset_iUnion (fun j => (E j).set) i)
    (fun _ _ hij => (hd hij).mono subset_closure subset_closure)
    (Localization.inside_eq_iSup hu hd) o

end Cutoff

end Vortex
end
