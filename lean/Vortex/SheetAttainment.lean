-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.SheetEnergy

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Truncated SphereTest SheetDecay Metric MeasureCurl
namespace SheetAttainment

/-- A compactly supported surface density in polar form. -/
def polar (σ : Measure X) (g : X → X) (hg : Measurable g)
    (hi : Integrable (fun x => ‖g x‖) σ) : Polar where
  mass := σ.withDensity (fun x => ENNReal.ofReal ‖g x‖)
  localFinite := by
    let := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
    infer_instance
  dir x := ‖g x‖⁻¹ • g x
  measurable := hg.norm.inv.smul hg
  unit := by
    apply (ae_withDensity_iff hg.norm.ennreal_ofReal).2
    refine ae_of_all _ fun x hx => ?_
    have hn : ‖g x‖ ≠ 0 := fun h => hx (by rw [h,ENNReal.ofReal_zero])
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn]

theorem surface_pairing (σ : Measure X) (g : X → X) (hg : Measurable g)
    (hi : Integrable (fun x => ‖g x‖) σ) (f : X → X) :
    pairing (polar σ g hg hi) f = ∫ x, ⟪f x,g x⟫_ℝ ∂σ := by
  unfold pairing polar
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul hg.norm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,← real_inner_smul_right]
  by_cases h : g x = 0
  · simp [h]
  · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

open scoped ContDiff in
/-- Stokes jump formula on a sphere, for a constant field inside and
a gradient of a smooth potential outside. -/
def Jump (σ : Measure X) (o : X) (R : ℝ) : Prop :=
  ∀ (b : X) (ψ : X → ℝ), ContDiffOn ℝ 2 ψ {0}ᶜ →
    ∀ u : Flow, ⇑u =ᵐ[volume] (fun x => if ‖x-o‖ < R then b else grad ψ (x-o)) →
    ∀ f : X → X, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ x, ⟪u x,curl f x⟫_ℝ) =
      ∫ x, ⟪f x,cross (R⁻¹ • (x-o)) (grad ψ (x-o) - b)⟫_ℝ ∂σ

def strength (R : ℝ) (o b x : X) : X := (3/(2*R)) • cross b (x-o)

theorem jump_formula {R : ℝ} (hR : 0 < R) (b y : X) (h : ‖y‖ = R) :
    cross (R⁻¹ • y) (grad (phi R b) y - b) = (3/(2*R)) • cross b y := by
  rw [grad_phi R b (h.symm ▸ hR : 0 < ‖y‖),h,
    show -(R^3/(2*R^3)) = -(1/2:ℝ) by field_simp]
  apply CurlTests.ext3 <;> simp [CurlTests.cross0,CurlTests.cross1,CurlTests.cross2] <;> ring

theorem smooth_phi (R : ℝ) (b : X) : ContDiffOn ℝ 2 (phi R b) {0}ᶜ := by
  have h : ContDiffOn ℝ 2 (fun x : X => ‖x‖) ({0} : Set X)ᶜ :=
    contDiffOn_id.norm ℝ (fun _ hx => hx)
  have hd : ContDiffOn ℝ 2 (fun x : X => R^3 / (2*‖x‖^3)) ({0} : Set X)ᶜ :=
    contDiffOn_const.div (contDiffOn_const.mul (h.pow 3))
      fun _ hx => mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  exact hd.neg.mul (contDiffOn_const.inner ℝ contDiffOn_id)

variable {R ρ : ℝ} {o : X} {σ : Measure X} [IsFiniteMeasure σ]

theorem sheet_curl (hR : 0 < R) (hσ : ∀ᵐ x ∂σ, ‖x-o‖ = R)
    (hj : Jump σ o R) (b : X) :
    ∃ m : Polar, IsCurl m (field hR o b) ∧ finiteVariation m o := by
  let g := strength R o b
  have hc : Continuous g := by
    unfold g strength
    simp only [← CurlTests.crossB_apply]
    fun_prop
  have hi : Integrable (fun x => ‖g x‖) σ := by
    refine (integrable_const (‖3/(2*R)‖ * (‖b‖ * R))).mono' hc.norm.aestronglyMeasurable ?_
    filter_upwards [hσ] with x hx
    rw [norm_norm]
    unfold g strength
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((Wake.cross_bound b (x-o)).trans_eq
      (by rw [hx])) (norm_nonneg _)
  refine ⟨polar σ g hc.measurable hi, ?_,?_⟩
  · intro f hf hk
    rw [hj b _ (smooth_phi R b) _ (representative hR o b) f hf hk,surface_pairing]
    apply integral_congr_ae
    filter_upwards [hσ] with x hx
    rw [jump_formula hR b _ hx]
    rfl
  · have hfin : IsFiniteMeasure (polar σ g hc.measurable hi).mass :=
      isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
    unfold finiteVariation
    apply (integrable_const (1:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _)))

/-- Nonzero translating sheets meet the measure hypothesis and attain the
unconfined energy floor. -/
theorem sharp (hd : CompactDensity) (hs : ScalarDensity)
    (hR : 0 < R) (hρ : 0 < ρ) (hσ : ∀ᵐ x ∂σ, ‖x-o‖ = R)
    (hj : Jump σ o R) {b : X} (hb : b ≠ 0) :
    let v := field hR o b
    v ∈ sol ∧ ∃ m : Polar, IsCurl m v ∧ finiteVariation m o ∧
      eff ρ R o m = (2*π*ρ*R^3) • b ∧ eff ρ R o m ≠ 0 ∧
      kinetic ρ v = ‖eff ρ R o m‖^2/(4*π*ρ*R^3) := by
  obtain ⟨m,hu,hm⟩ := sheet_curl hR hσ hj b
  have hsol := (sheet_duality hd hR o b).1
  have he : eff ρ R o m = (2*π*ρ*R^3) • b := by
    rw [effective_eq hd hs hR hm hu hsol,meanImpulse,field_integral,smul_smul]
    congr 1
    ring
  refine ⟨hsol,m,hu,hm,he,?_,?_⟩
  · rw [he]
    exact smul_ne_zero (by positivity) hb
  · rw [he, kinetic, norm_sq hd hs hR, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring

end SheetAttainment

end Vortex
end
