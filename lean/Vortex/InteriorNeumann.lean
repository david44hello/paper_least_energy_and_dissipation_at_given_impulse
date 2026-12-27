-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Joint
public import Vortex.BallGram

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex

namespace Region

/-- Restrictions of smooth global gradients, extended by zero. -/
def restrictedGradients (D : Region) : Set Flow :=
  {u : Flow | ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧
    ⇑u =ᵐ[volume] D.set.indicator (grad φ)}

/-- A weak interior Neumann potential with its gradient in the
L² closure of restricted smooth gradients. -/
structure InteriorNeumann (D : Region) (f : X → X) (χ : X → ℝ) (g : Flow) : Prop where
  rep : ⇑g =ᵐ[volume] D.set.indicator (grad χ)
  density : g ∈ closure D.restrictedGradients
  weak : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x in D.set, ⟪grad χ x, grad φ x⟫_ℝ) =
      ∫ x in D.set, ⟪f x, grad φ x⟫_ℝ

variable {D : Region} {v g : Flow} {f : X → X} {χ : X → ℝ}

private theorem inner_on_region {u t : Flow} {F G : X → X}
    (hu : ⇑u =ᵐ[volume] D.set.indicator F) (ht : ⇑t =ᵐ[volume] G) :
    ⟪u,t⟫_ℝ = ∫ x in D.set, ⟪F x, G x⟫_ℝ := by
  rw [L2.inner_def, ← integral_indicator D.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [hu, ht] with x hx hy
  by_cases h : x ∈ D.set <;> simp [hx, hy, h]

theorem InteriorNeumann.decomposition (h : D.InteriorNeumann f χ g)
    (hv : ⇑v =ᵐ[volume] D.set.indicator f) :
    v - g ∈ D.inside ∧ g ∈ D.insideᗮ := by
  have hz : agrees D.setᶜ (v - g) 0 := by
    filter_upwards [hv, h.rep, Lp.coeFn_sub v g] with x hx hy hs he
    change x ∉ D.set at he
    rw [hs, Pi.sub_apply, hx, hy, Set.indicator_of_notMem he, Set.indicator_of_notMem he]
    exact sub_self _
  have hs : v - g ∈ sol := by
    suffices ho : gradients ≤ (innerSL ℝ (v - g)).ker by
      exact (Submodule.mem_orthogonal' gradients (v - g)).mpr fun t ht => ho ht
    rw [gradients, Submodule.span_le]
    rintro t ⟨φ, hφ, hc, ht⟩
    change ⟪v - g,t⟫_ℝ = 0
    rw [inner_sub_left, sub_eq_zero, inner_on_region hv ht, inner_on_region h.rep ht]
    exact (h.weak φ hφ hc).symm
  have hd : D.restrictedGradients ⊆ (D.insideᗮ : Set Flow) := by
    rintro u ⟨φ, hφ, hu⟩
    have ha : agrees D.set u (grad φ) := by
      filter_upwards [hu] with x hx he
      exact hx.trans (Set.indicator_of_mem he (grad φ))
    exact D.gradients_inside u φ ha hφ
  exact ⟨⟨hs, hz⟩, closure_minimal hd D.inside.isClosed_orthogonal h.density⟩

theorem InteriorNeumann.projection (h : D.InteriorNeumann f χ g)
    (hv : ⇑v =ᵐ[volume] D.set.indicator f) :
    D.inside.starProjection v = v - g := by
  obtain ⟨hw, hg⟩ := h.decomposition hv
  apply Submodule.eq_starProjection_of_mem_orthogonal hw
  rwa [sub_sub_cancel]

end Region

namespace Cutoff

variable {D : Region} (η : Cutoff D) {o : X}
    {χ : Axis → X → ℝ} {g : Axis → Flow}

theorem dropped_eq_zhukovskii
    (h : ∀ i, D.InteriorNeumann (rot o i) (χ i) (g i)) :
    dropped D.inside (η.rotations o) = g := by
  funext i
  have hv : ⇑(η.rotations o i) =ᵐ[volume] D.set.indicator (rot o i) :=
    η.mode_rep o (.inl i)
  change η.rotations o i - D.inside.starProjection (η.rotations o i) = g i
  rw [(h i).projection hv, sub_sub_cancel]

theorem rigid_gram (o : X) :
    gram ℝ (η.rotations o) =
      Matrix.of fun i j => ∫ x in D.set, ⟪rot o i x, rot o j x⟫_ℝ := by
  ext i j
  exact Ball.cutoff_pair D.isOpen.measurableSet
    (η.mode_rep o (.inl i)) (η.mode_rep o (.inl j))

theorem dropped_gram
    (h : ∀ i, D.InteriorNeumann (rot o i) (χ i) (g i)) :
    gram ℝ (dropped D.inside (η.rotations o)) =
      Matrix.of fun i j => ∫ x in D.set, ⟪grad (χ i) x, grad (χ j) x⟫_ℝ := by
  rw [η.dropped_eq_zhukovskii h]
  ext i j
  exact Ball.cutoff_pair D.isOpen.measurableSet (h i).rep (h j).rep

/-- The Stokes–Zhukovskii inertia is the rigid inertia minus the
Gram matrix of the interior rotation-potential gradients. -/
theorem inertia_subtraction
    (h : ∀ i, D.InteriorNeumann (rot o i) (χ i) (g i)) :
    η.inertia o =
      (Matrix.of fun i j => ∫ x in D.set, ⟪rot o i x, rot o j x⟫_ℝ) -
      (Matrix.of fun i j => ∫ x in D.set, ⟪grad (χ i) x, grad (χ j) x⟫_ℝ) := by
  rw [(η.rigid_comparison o 0).1, η.rigid_gram o, η.dropped_gram h]

end Cutoff

end Vortex
end
