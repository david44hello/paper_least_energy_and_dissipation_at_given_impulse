-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.WakeDivergence
public import Vortex.Dissipation

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Region

open CurlTests

/-- Curl integration by parts against a scalar test times a constant vector. -/
private theorem curl_parts {f : X → X} {φ : X → ℝ}
    (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (b : X) :
    (∫ x, ⟪curl (fun y => φ y • b) x, f x⟫_ℝ) =
      ∫ x, ⟪b, curl f x⟫_ℝ * φ x := by
  have hcurl (x : X) : curl (fun y => φ y • b) x = cross (grad φ x) b := by
    have d (v : X) : fderiv ℝ (fun y => φ y • b) x v = fderiv ℝ φ x v • b :=
      congrArg (fun L : X →L[ℝ] X => L v)
        ((hφ.differentiable (by simp) x).hasFDerivAt.smul_const b).fderiv
    simp only [curl, d, Fin.sum_univ_three]
    apply ext3 <;>
      simp +decide [grad, cross0, cross1, cross2, unit_coord, smul_eq_mul] <;> ring
  have hdiv (x : X) : WakeDivergence.div (crossB b ∘ f) x = -⟪b, curl f x⟫_ℝ := by
    have d (v : X) : fderiv ℝ (crossB b ∘ f) x v = cross b (fderiv ℝ f x v) :=
      congrArg (fun L : X →L[ℝ] X => L v)
        ((crossB b).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    simp +decide [WakeDivergence.div, d, curl, PiLp.inner_apply,
      Fin.sum_univ_three, cross0, cross1, cross2, unit_coord]
    ring
  simpa only [Function.comp_apply, crossB_apply, Wake.cross_pair, hcurl, hdiv,
    neg_mul, integral_neg, neg_neg] using
    WakeDivergence.integral_inner_grad ((crossB b).contDiff.comp hf) hφ hc

private theorem curl_test_zero {D : Region} {g : Flow} {f : X → X}
    (ha : agrees D.set g f) (hf : ContDiff ℝ 1 f) (hg : g ∈ D.insideᗮ)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D.set) (b : X) :
    (∫ x, ⟪b, curl f x⟫_ℝ * φ x) = 0 := by
  let ψ : X → X := fun x => φ x • b
  have hψ : ContDiff ℝ ∞ ψ := hφ.smul contDiff_const
  have hk : HasCompactSupport ψ := hc.smul_right (f' := fun _ => b)
  have ht : tsupport ψ ⊆ tsupport φ := by
    apply closure_mono
    intro x hx he
    exact hx (by simp [ψ, show φ x = 0 from he])
  have hz (x : X) (hx : x ∉ D.set) : curl ψ x = 0 := by
    have h : x ∉ tsupport ψ := fun hm => hx (hs (ht hm))
    simp [curl, fderiv_of_notMem_tsupport ℝ h, cross]
  let w : Flow := (curl_mem hψ hk).toLp (curl ψ)
  have hw : ⇑w =ᵐ[volume] curl ψ := MemLp.coeFn_toLp _
  have hv : agrees D.setᶜ w 0 := by
    filter_upwards [hw] with x he hx
    exact he.trans (hz x hx)
  have hi : w ∈ D.inside := ⟨Solenoidal.div_curl ψ hψ hk w hw, hv⟩
  have hφ₁ : ContDiff ℝ 1 φ :=
    hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  calc
    _ = ∫ x, ⟪curl ψ x, f x⟫_ℝ := (curl_parts hf hφ₁ hc b).symm
    _ = ⟪w, g⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hw, ha] with x he h
      rw [he]
      by_cases hx : x ∈ D.set
      · rw [h hx]
      · simp [hz x hx]
    _ = 0 := Submodule.inner_right_of_mem_orthogonal hi hg

/-- Orthogonality to confined solenoidal fields forces the classical curl
of any C¹ representative to vanish throughout the region. -/
theorem local_exact (D : Region) : D.LocalExact := by
  intro g f ha hf hg x hx
  by_contra hn
  let b := curl f x
  let p : X → ℝ := fun y => ⟪b, curl f y⟫_ℝ
  have hcurl : Continuous (curl f) := by
    have hd := hf.continuous_fderiv (by simp)
    unfold curl
    simp only [← crossB_apply]
    fun_prop
  have hp : Continuous p := (innerSL ℝ b).continuous.comp hcurl
  have hpos : 0 < p x := by
    change 0 < ⟪curl f x, curl f x⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hu : D.set ∩ {y | 0 < p y} ∈ 𝓝 x :=
    (D.isOpen.inter (isOpen_lt continuous_const hp)).mem_nhds ⟨hx, hpos⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let φ : ContDiffBump x := ⟨r/2, r, by positivity, by linarith⟩
  have hφ : ContDiff ℝ ∞ (φ : X → ℝ) := φ.contDiff
  have hs : tsupport (φ : X → ℝ) ⊆ D.set ∩ {y | 0 < p y} := by
    rw [φ.tsupport_eq]
    exact hsub
  have hz : (∫ y, p y * φ y) = 0 :=
    curl_test_zero ha hf hg hφ φ.hasCompactSupport (fun _ hy => (hs hy).1) b
  have hnn (y : X) : 0 ≤ p y * φ y := by
    by_cases hy : y ∈ tsupport (φ : X → ℝ)
    · exact mul_nonneg (le_of_lt (hs hy).2) (φ.nonneg' y)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hc : Continuous (fun y => p y * φ y) := hp.mul hφ.continuous
  have hi : Integrable (fun y => p y * φ y) volume :=
    hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hae : (fun y => p y * φ y) =ᵐ[volume.restrict D.set] (fun _ => (0 : ℝ)) :=
    ae_restrict_of_ae ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hi).mp hz)
  have he : p x * φ x = 0 :=
    Measure.eqOn_open_of_ae_eq hae D.isOpen hc.continuousOn continuous_const.continuousOn hx
  rw [show φ x = 1 from φ.eventuallyEq_one.eq_of_nhds, mul_one] at he
  exact hpos.ne' he

end Vortex.Region
end
