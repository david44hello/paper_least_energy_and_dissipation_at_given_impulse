-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Realization
public import Vortex.Bumps
public import Vortex.Neumann

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.MeanZero

set_option autoImplicit false

theorem grad_pair (f : X → ℝ) (x v : X) :
    ⟪grad f x, v⟫_ℝ = fderiv ℝ f x v := by
  have hv : (∑ i : Axis, v i • unitVec i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec]
      using (EuclideanSpace.basisFun Axis ℝ).sum_repr v
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (∑ i : Axis, v i * fderiv ℝ f x (unitVec i)) = _
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fderiv ℝ f x) hv

private theorem cutoff_bound {η : X → ℝ} {C : ℝ} (b x v : X)
    (hd : DifferentiableAt ℝ η x) (hη : |η x| ≤ 1)
    (hC : ‖fderiv ℝ η x‖ ≤ C) :
    ‖⟪grad (fun y => η y * ⟪b,y⟫_ℝ) x, v⟫_ℝ‖ ≤
      ‖b‖ * ‖v‖ + ‖b‖ * C * (‖x‖ * ‖v‖) := by
  have hp : HasFDerivAt (fun y => η y * ⟪b,y⟫_ℝ)
      (η x • innerSL ℝ b + ⟪b,x⟫_ℝ • fderiv ℝ η x) x :=
    hd.hasFDerivAt.mul (innerSL ℝ b).hasFDerivAt
  rw [grad_pair, hp.fderiv]
  change ‖η x * ⟪b,v⟫_ℝ + ⟪b,x⟫_ℝ * fderiv ℝ η x v‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_eq_abs (η x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hη).trans
      (norm_inner_le_norm (𝕜 := ℝ) b v)
  · rw [norm_mul, mul_mul_mul_comm ‖b‖ C ‖x‖ ‖v‖]
    have hv : ‖fderiv ℝ η x v‖ ≤ C * ‖v‖ :=
      ((fderiv ℝ η x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
    exact mul_le_mul (norm_inner_le_norm (𝕜 := ℝ) b x) hv
      (norm_nonneg _) (by positivity)

variable {w : Flow}

/-- An integrable solenoidal field with finite absolute first moment has zero mean. -/
theorem integral_eq_zero (hw : w ∈ sol)
    (hi : Integrable (fun x => ‖w x‖))
    (hm : Integrable (fun x => ‖x‖ * ‖w x‖)) :
    (∫ x, w x) = 0 := by
  have hwi := (integrable_norm_iff (Lp.aestronglyMeasurable w)).mp hi
  obtain ⟨η, C, _, hη, ht⟩ := Bumps.exhaustion
  apply ext_inner_left ℝ
  intro b
  rw [inner_zero_right, ← integral_inner hwi]
  let φ (n : ℕ) := η n * ⇑(innerSL ℝ b)
  have hd (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    (hη n).1.mul (innerSL ℝ b).contDiff
  have hc (n : ℕ) : HasCompactSupport (φ n) :=
    (hη n).2.1.mul_right
  have hmem (n : ℕ) := Region.grad_mem (hd n) (hc n)
  have hz (n : ℕ) : (∫ x, ⟪grad (φ n) x, w x⟫_ℝ) = 0 := by
    let g : Flow := (hmem n).toLp _
    have hg : ⇑g =ᵐ[volume] grad (φ n) := MemLp.coeFn_toLp _
    have hgm : g ∈ gradients :=
      Submodule.subset_span ⟨_, hd n, hc n, hg⟩
    calc
      _ = ⟪g,w⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        rw [hx]
      _ = 0 := Submodule.inner_right_of_mem_orthogonal hgm hw
  have hB : Integrable (fun x => ‖b‖ * ‖w x‖ + ‖b‖ * C * (‖x‖ * ‖w x‖)) :=
    (hi.const_mul ‖b‖).add (hm.const_mul (‖b‖ * C))
  have hlim : Tendsto (fun n => ∫ x, ⟪grad (φ n) x, w x⟫_ℝ) atTop
      (𝓝 (∫ x, ⟪b,w x⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ hB ?_ ?_
    · intro n
      exact (hmem n).aestronglyMeasurable.inner (Lp.aestronglyMeasurable w)
    · intro n
      exact ae_of_all _ fun x => cutoff_bound b x (w x)
        ((hη n).1.differentiable (by simp) x) ((hη n).2.2.1 x) ((hη n).2.2.2 x)
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [ht x] with n hn
      have he : φ n =ᶠ[𝓝 x] ⇑(innerSL ℝ b) := by
        filter_upwards [hn] with y hy
        simp [φ, hy]
      rw [grad_pair, he.fderiv_eq, ContinuousLinearMap.fderiv, innerSL_apply_apply]
  exact tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
    (Eventually.of_forall hz)

theorem first_moment_at (hi : Integrable (fun x => ‖w x‖))
    (hm : Integrable (fun x => ‖x‖ * ‖w x‖)) (o : X) :
    Integrable (fun x => ‖x-o‖ * ‖w x‖) := by
  have hc : Continuous (fun x : X => ‖x-o‖) :=
    (continuous_id.sub continuous_const).norm
  refine (hm.add (hi.const_mul ‖o‖)).mono'
    (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w).norm) ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le x o) (norm_nonneg _)

/-- The global impulse of a solenoidal field is independent of the origin. -/
theorem globalImpulse_eq (hw : w ∈ sol)
    (hi : Integrable (fun x => ‖w x‖))
    (hm : Integrable (fun x => ‖x‖ * ‖w x‖))
    (ρ : ℝ) (o₁ o₂ : X) :
    Wake.globalImpulse ρ o₁ w = Wake.globalImpulse ρ o₂ w := by
  have hwi := (integrable_norm_iff (Lp.aestronglyMeasurable w)).mp hi
  have ha (o : X) := Wake.cross_mem (first_moment_at hi hm o)
  unfold Wake.globalImpulse
  apply congrArg (fun z : X => (ρ/2) • z)
  apply sub_eq_zero.mp
  rw [← integral_sub (ha o₁) (ha o₂)]
  calc
    _ = ∫ x, CurlTests.crossB (o₂-o₁) (w x) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change CurlTests.crossB.flip (w x) (x-o₁) -
        CurlTests.crossB.flip (w x) (x-o₂) = CurlTests.crossB.flip (w x) (o₂-o₁)
      rw [← map_sub, sub_sub_sub_cancel_left]
    _ = 0 := by
      rw [(CurlTests.crossB (o₂-o₁)).integral_comp_comm hwi,
        integral_eq_zero hw hi hm, map_zero]

theorem integral_eq_zero_of_momentDensity {p : ℝ} {o : X}
    (hw : w ∈ sol) (hp : 5/2 < p)
    (hm : Integrable (Wake.momentDensity p o w)) :
    (∫ x, w x) = 0 := by
  obtain ⟨hi, hx⟩ := Wake.first_moment (Wake.absolute hp hm)
  exact integral_eq_zero hw hi hx

theorem globalImpulse_eq_of_momentDensity {p : ℝ} {o : X}
    (hw : w ∈ sol) (hp : 5/2 < p)
    (hm : Integrable (Wake.momentDensity p o w))
    (ρ : ℝ) (o₁ o₂ : X) :
    Wake.globalImpulse ρ o₁ w = Wake.globalImpulse ρ o₂ w := by
  obtain ⟨hi, hx⟩ := Wake.first_moment (Wake.absolute hp hm)
  exact globalImpulse_eq hw hi hx ρ o₁ o₂

end Vortex.MeanZero
end
