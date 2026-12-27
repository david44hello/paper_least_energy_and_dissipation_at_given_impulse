-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.GlobalShift

@[expose] public section
noncomputable section

open MeasureTheory Filter Metric TopologicalSpace
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.HasVorticity

variable {u w : Flow} {D : Region} {Ω : Set X}

theorem mem_sol (h : HasVorticity u w) : w ∈ sol := by
  suffices hs : gradients ≤ (innerSL ℝ w).ker from
    (Submodule.mem_orthogonal' gradients w).mpr fun g hg => hs hg
  rw [gradients, Submodule.span_le]
  rintro g ⟨φ, hφ, hc, hg⟩
  change ⟪w,g⟫_ℝ = 0
  have hd : ContDiff ℝ ∞ (grad φ) := by
    apply (contDiff_piLp 2).2
    intro i
    change ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (unitVec i))
    exact (contDiff_infty_iff_fderiv.mp hφ).2.clm_apply contDiff_const
  have hk : HasCompactSupport (grad φ) := by
    let G (L : X →L[ℝ] ℝ) : X := WithLp.toLp 2 (fun i => L (unitVec i))
    change HasCompactSupport (G ∘ fderiv ℝ φ)
    apply (hc.fderiv ℝ).comp_left
    rfl
  rw [L2.inner_def]
  calc
    _ = ∫ x, ⟪w x, grad φ x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
    _ = 0 := by
      rw [← h.2 (grad φ) hd hk]
      simp [GlobalShift.curl_grad hφ]

theorem mem_inside_of_vanish (h : HasVorticity u w) (hw : w ∈ vanish D.setᶜ) :
    w ∈ D.inside :=
  ⟨h.mem_sol, hw⟩

private theorem exterior_smul_zero (h : HasVorticity u w)
    (hu : u ∈ (exteriorTests Ω)ᗮ) {χ : X → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ (closure Ω)ᶜ) :
    (fun x => χ x • w x) =ᵐ[volume] (fun _ => 0) := by
  have hw := (Lp.memLp w).locallyIntegrable (by norm_num)
  have hl : LocallyIntegrable (fun x => χ x • w x) volume :=
    (hw.integrable_smul_left_of_hasCompactSupport hχ.continuous hc).locallyIntegrable
  have hz : LocallyIntegrable (fun _ : X => (0 : X)) volume :=
    continuous_const.locallyIntegrable
  apply ae_eq_of_integral_contDiff_smul_eq hl hz
  intro g hg hgc
  simp only [smul_zero, integral_zero]
  apply ext_inner_left ℝ
  intro b
  rw [inner_zero_right,
    ← integral_inner (hl.integrable_smul_left_of_hasCompactSupport hg.continuous hgc)]
  let f := fun x => g x • (χ x • b)
  have hf : ContDiff ℝ ∞ f := hg.smul (hχ.smul contDiff_const)
  have hfc : HasCompactSupport f := hgc.smul_right (f' := fun x => χ x • b)
  have ht : tsupport f ⊆ tsupport χ := by
    apply closure_mono
    intro x hx he
    have h0 : χ x = 0 := he
    exact hx (by simp [f, h0])
  let v := (curl_mem hf hfc).toLp (curl f)
  have hv : ⇑v =ᵐ[volume] curl f := (curl_mem hf hfc).coeFn_toLp
  have hm : v ∈ exteriorTests Ω :=
    Submodule.subset_span ⟨f, hf, hfc, ht.trans hs, hv⟩
  have h0 : (∫ x, ⟪w x, f x⟫_ℝ) = 0 := by
    rw [← h.2 f hf hfc, ← Submodule.inner_left_of_mem_orthogonal hm hu, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  simpa only [f, real_inner_smul_right, real_inner_comm b] using h0

theorem vanish_exterior (h : HasVorticity u w) (hu : u ∈ (exteriorTests Ω)ᗮ) :
    w ∈ vanish (closure Ω)ᶜ := by
  let c := denseSeq X
  have hd : DenseRange c := denseRange_denseSeq X
  let I := {p : ℕ × ℚ // 0 < (p.2 : ℝ) ∧
    closedBall (c p.1) (p.2 : ℝ) ⊆ (closure Ω)ᶜ}
  let b (i : I) : ContDiffBump (c i.1.1) :=
    ⟨(i.1.2 : ℝ)/2, i.1.2, half_pos i.2.1, half_lt_self i.2.1⟩
  have hz (i : I) : ∀ᵐ x ∂volume, b i x • w x = 0 := by
    have hs : tsupport (b i) ⊆ (closure Ω)ᶜ := by
      rw [(b i).tsupport_eq]
      exact i.2.2
    exact h.exterior_smul_zero hu (b i).contDiff (b i).hasCompactSupport hs
  change agrees (closure Ω)ᶜ w 0
  filter_upwards [ae_all_iff.mpr hz] with x hx he
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds he)
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (half_pos hr)
  obtain ⟨y, hy, ⟨n, rfl⟩⟩ := mem_closure_iff_nhds.mp (hd x)
    (ball x ((q : ℝ)/2)) (ball_mem_nhds x (half_pos hq))
  rw [mem_ball] at hy
  have hsub : closedBall (c n) (q : ℝ) ⊆ (closure Ω)ᶜ := by
    intro z hz'
    apply hs
    rw [mem_closedBall] at hz' ⊢
    exact (dist_triangle z (c n) x).trans (by linarith)
  let i : I := ⟨(n, q), hq, hsub⟩
  have hi : x ∈ ball (c n) ((q : ℝ)/2) := by
    rw [mem_ball, dist_comm]
    exact hy
  have hone : b i x = 1 := ((b i).eventuallyEq_one_of_mem_ball hi).eq_of_nhds
  change w x = (0:X)
  simpa only [hone, one_smul] using hx i

theorem vanish_of_admissible (h : HasVorticity u w) (hu : u ∈ admissible Ω)
    (hn : volume (frontier Ω) = 0) : w ∈ vanish Ωᶜ := by
  have he : agrees (closure Ω)ᶜ w 0 := h.vanish_exterior hu.2
  have hb : ∀ᵐ x ∂volume, x ∉ frontier Ω := by simpa [ae_iff] using hn
  change agrees Ωᶜ w 0
  filter_upwards [he, hb] with x hx hbd ho
  exact hx (fun hcl => hbd ⟨hcl, fun hi => ho (interior_subset hi)⟩)

theorem mem_inside_of_admissible (h : HasVorticity u w) (hu : u ∈ admissible D.set)
    (hn : volume (frontier D.set) = 0) : w ∈ D.inside :=
  h.mem_inside_of_vanish (h.vanish_of_admissible hu hn)

end Vortex.HasVorticity
end
