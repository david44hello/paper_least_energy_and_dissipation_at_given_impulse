-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Dissipation

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Components

set_option autoImplicit false

/-- Confined fields on disjoint regions are orthogonal in L². -/
theorem inside_inner_eq_zero {A B : Region} (h : Disjoint A.set B.set)
    {u w : Flow} (hu : u ∈ A.inside) (hw : w ∈ B.inside) :
    ⟪u, w⟫_ℝ = 0 := by
  have hz : agrees A.setᶜ u 0 := hu.2
  refine Vortex.disjoint_inner (Ω := B.set) ?_ hw.2
  change agrees B.set u 0
  filter_upwards [hz] with x hx hB
  exact hx (fun hA => Set.disjoint_left.mp h hA hB)

variable {κ : Type*} {E : κ → Region} {D : Region}

/-- A field annihilating every component annihilates their supremum. -/
theorem orthogonal_of_components (hloc : D.inside = ⨆ i, (E i).inside)
    {u : Flow} (hu : ∀ i, u ∈ (E i).insideᗮ) : u ∈ D.insideᗮ := by
  let S := ⨅ i, (E i).insideᗮ
  have hs : u ∈ S := (Submodule.mem_iInf (fun i => (E i).insideᗮ)).2 hu
  have hle : D.inside ≤ Sᗮ := by
    rw [hloc]
    refine iSup_le fun i => (E i).inside.le_orthogonal_orthogonal.trans ?_
    exact Submodule.orthogonal_le (iInf_le (fun k => (E k).insideᗮ) i)
  exact Submodule.orthogonal_le hle (S.le_orthogonal_orthogonal hs)

variable [Fintype κ]

/-- Testing the sum against one component leaves only its own projection. -/
theorem sum_project_inner
    (hdis : Pairwise fun i k => Disjoint (E i).set (E k).set)
    (v : Axis → Flow) (j : Axis) (i : κ) {u : Flow} (hu : u ∈ (E i).inside) :
    ⟪∑ k, project (E k).inside v j, u⟫_ℝ =
      ⟪project (E i).inside v j, u⟫_ℝ := by
  rw [sum_inner]
  exact Fintype.sum_eq_single i fun k hki =>
    inside_inner_eq_zero (hdis hki) (proj_mem (E k).inside v j) hu

/-- The residual of the summed projections annihilates each component. -/
theorem residual_orthogonal
    (hdis : Pairwise fun i k => Disjoint (E i).set (E k).set)
    (v : Axis → Flow) (j : Axis) (i : κ) :
    v j - (∑ k, project (E k).inside v j) ∈ (E i).insideᗮ := by
  refine (Submodule.mem_orthogonal' _ _).2 ?_
  intro u hu
  rw [inner_sub_left, sum_project_inner hdis v j i hu, ← inner_sub_left]
  exact (E i).inside.starProjection_inner_eq_zero (v j) u hu

/-- Projection onto the localized confined space is the sum of the
component projections. -/
theorem project_eq_sum
    (hdis : Pairwise fun i k => Disjoint (E i).set (E k).set)
    (hloc : D.inside = ⨆ i, (E i).inside)
    (v : Axis → Flow) (j : Axis) :
    project D.inside v j = ∑ i, project (E i).inside v j := by
  have hle (i : κ) : (E i).inside ≤ D.inside := by
    rw [hloc]
    exact le_iSup (fun k => (E k).inside) i
  change D.inside.starProjection (v j) = _
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · exact D.inside.sum_mem fun i _ => hle i (proj_mem (E i).inside v j)
  · exact orthogonal_of_components hloc (residual_orthogonal hdis v j)

/-- Inertia is additive for disjoint localized components with common tests. -/
theorem inertia_eq_sum
    (hdis : Pairwise fun i k => Disjoint (E i).set (E k).set)
    (hloc : D.inside = ⨆ i, (E i).inside)
    (v : Axis → Flow) :
    D.inertia v = ∑ i, (E i).inertia v := by
  ext j k
  simp only [Matrix.sum_apply, Region.inertia, gram_apply]
  rw [project_eq_sum hdis hloc v j, project_eq_sum hdis hloc v k, inner_sum]
  exact Finset.sum_congr rfl fun i _ =>
    sum_project_inner hdis v j i (proj_mem (E i).inside v k)

end Vortex.Components
end
