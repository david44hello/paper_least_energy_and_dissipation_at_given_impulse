-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Neumann

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Localization

set_option autoImplicit false

variable {κ : Type*} [Finite κ] {E : κ → Region} {D : Region}

theorem core_mem (hD : D.set = ⋃ i, (E i).set)
    (hd : Pairwise fun i j => Disjoint (closure (E i).set) (closure (E j).set))
    {w : Flow} (hw : w ∈ D.inside) (i : κ) :
    (E i).core w ∈ (E i).inside := by
  let K := ⋃ j : {j : κ // j ≠ i}, closure (E j.1).set
  have hK : IsClosed K := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hsep : Disjoint K (closure (E i).set) := by
    apply Set.disjoint_iUnion_left.mpr
    intro j
    exact hd j.2
  obtain ⟨η, hη, hzero, hone⟩ :
      ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧
        (∀ᶠ x in 𝓝ˢ K, η x = 0) ∧
        (∀ᶠ x in 𝓝ˢ (closure (E i).set), η x = 1) := by
    obtain ⟨χ, h₀, h₁, _⟩ :=
      exists_contMDiffMap_zero_one_nhds_of_isClosed (modelWithCornersSelf ℝ X)
        (n := ⊤) hK isClosed_closure hsep
    exact ⟨χ, χ.contMDiff.contDiff, h₀, h₁⟩
  refine ⟨?_, (E i).core_confined w⟩
  suffices h : gradients ≤ (innerSL ℝ ((E i).core w)).ker by
    exact (Submodule.mem_orthogonal' gradients _).mpr fun g hg => h hg
  rw [gradients, Submodule.span_le]
  rintro g ⟨f, hf, hc, hg⟩
  change ⟪(E i).core w, g⟫_ℝ = 0
  have hs : HasCompactSupport (η * f) := hc.mul_left
  let v := (Region.grad_mem (hη.mul hf) hs).toLp _
  have hv : ⇑v =ᵐ[volume] grad (η * f) := MemLp.coeFn_toLp _
  have hvg : v ∈ gradients := Submodule.subset_span ⟨_, hη.mul hf, hs, hv⟩
  refine Eq.trans ?_ (Submodule.inner_left_of_mem_orthogonal hvg hw.1)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have hcore : ⇑((E i).core w) =ᵐ[volume] (E i).set.indicator w :=
    MemLp.coeFn_toLp _
  have hw0 : ∀ᵐ x ∂volume, x ∉ D.set → w x = 0 := hw.2
  filter_upwards [hcore, hg, hv, hw0] with x hx hgx hvx hwx
  rw [hx, hgx, hvx]
  by_cases hi : x ∈ (E i).set
  · have he : η * f =ᶠ[𝓝 x] f := by
      filter_upwards [hone.filter_mono (nhds_le_nhdsSet (subset_closure hi))] with y hy
      simp [hy]
    rw [Set.indicator_of_mem hi, grad, grad, he.fderiv_eq]
  · rw [Set.indicator_of_notMem hi, inner_zero_left]
    by_cases hxD : x ∈ D.set
    · rw [hD] at hxD
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxD
      have hji : j ≠ i := by
        rintro rfl
        exact hi hj
      have hxK : x ∈ K := Set.mem_iUnion.mpr ⟨⟨j, hji⟩, subset_closure hj⟩
      have he : η * f =ᶠ[𝓝 x] (0 : X → ℝ) := by
        filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hxK)] with y hy
        simp [hy]
      have hz : grad (η * f) x = 0 := by
        apply PiLp.ext
        intro k
        simp [grad, he.fderiv_eq]
      rw [hz, inner_zero_right]
    · rw [hwx hxD, inner_zero_left]

theorem inside_eq_iSup (hD : D.set = ⋃ i, (E i).set)
    (hd : Pairwise fun i j => Disjoint (closure (E i).set) (closure (E j).set)) :
    D.inside = ⨆ i, (E i).inside := by
  classical
  let := Fintype.ofFinite κ
  have hsub (i : κ) : (E i).set ⊆ D.set := by
    rw [hD]
    exact Set.subset_iUnion (fun j => (E j).set) i
  refine le_antisymm ?_ (iSup_le fun i => confined_mono (hsub i))
  intro w hw
  have hsum : (∑ i, (E i).core w) = w := by
    apply Lp.ext
    have ha : ∀ᵐ x ∂volume, ∀ i, x ∈ (E i).set → (E i).core w x = w x :=
      ae_all_iff.mpr fun i => (E i).core_agrees w
    have hz : ∀ᵐ x ∂volume, ∀ i, x ∉ (E i).set → (E i).core w x = 0 :=
      ae_all_iff.mpr fun i => (E i).core_confined w
    have hw0 : ∀ᵐ x ∂volume, x ∉ D.set → w x = 0 := hw.2
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (E i).core w), ha, hz, hw0]
      with x hs hax hzx hwx
    rw [hs, Finset.sum_apply]
    by_cases hx : x ∈ D.set
    · rw [hD] at hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact hax i hi
      · intro j _ hji
        exact hzx j fun hj =>
          Set.disjoint_left.mp (hd hji) (subset_closure hj) (subset_closure hi)
    · rw [hwx hx]
      exact Finset.sum_eq_zero fun i _ => hzx i fun hi => hx (hsub i hi)
  rw [← hsum]
  exact Submodule.sum_mem_iSup fun i => core_mem hD hd hw i

end Vortex.Localization
end
