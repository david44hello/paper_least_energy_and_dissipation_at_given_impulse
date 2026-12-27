-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.VirtualMass

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.DiskSupport

set_option autoImplicit false

/-- The intersection of the exterior potential spaces is characterized by
distributional curl supported on the limiting closed set. -/
theorem disk_space (D : ℕ → Region) (h : Antitone (fun n => (D n).set))
    (S : Set X) (hS : IsClosed S) (hi : (⋂ n, closure (D n).set) = S)
    (hex : ∀ n, (D n).NoPeriods) (hc : DivCurl) :
    (⨅ n, (D n).potential) = admissible S := by
  have hlim : closure S = ⋂ n, closure (D n).set :=
    hS.closure_eq.trans hi.symm
  apply le_antisymm
  · let P : Submodule ℝ Flow := ⨅ n, (D n).potential
    have ha (n : ℕ) : P ≤ admissible (D n).set :=
      (iInf_le (fun i => (D i).potential) n).trans ((D n).potential_admissible hc)
    have ht : exteriorTests S ≤ Pᗮ := by
      apply Submodule.span_le.mpr
      rintro g ⟨f, hf, hk, hs, he⟩
      rw [hlim] at hs
      have hcl : Antitone (fun n => closure (D n).set) :=
        fun _ _ hij => closure_mono (h hij)
      obtain ⟨n, hn⟩ := hk.isCompact.elim_directed_family_closed
        (fun i => closure (D i).set) (fun _ => isClosed_closure)
        (Set.subset_compl_iff_disjoint_right.mp hs) hcl.directed_ge
      have hg : g ∈ exteriorTests (D n).set := by
        apply Submodule.subset_span
        exact ⟨f, hf, hk, Set.subset_compl_iff_disjoint_right.mpr hn, he⟩
      exact (Submodule.mem_orthogonal P g).mpr fun u hu =>
        Submodule.inner_left_of_mem_orthogonal hg (ha n hu).2
    intro u hu
    refine ⟨(ha 0 hu).1, (Submodule.mem_orthogonal (exteriorTests S) u).mpr ?_⟩
    exact fun g hg => Submodule.inner_left_of_mem_orthogonal hu (ht hg)
  · refine le_iInf fun n => ?_
    have hs : closure S ⊆ closure (D n).set := by
      rw [hlim]
      exact Set.iInter_subset _ n
    have ht : exteriorTests (D n).set ≤ exteriorTests S := by
      apply Submodule.span_mono
      rintro g ⟨f, hf, hk, hfS, he⟩
      exact ⟨f, hf, hk, hfS.trans (Set.compl_subset_compl.mpr hs), he⟩
    intro u hu
    have ha : u ∈ admissible (D n).set :=
      ⟨hu.1, Submodule.orthogonal_le ht hu.2⟩
    exact ⟨ha.1, hex n ha⟩

end Vortex.DiskSupport
end
