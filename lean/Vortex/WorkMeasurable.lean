-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Bumps
public import Vortex.Global
public import Vortex.Shift
public import Vortex.Stroke

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace Vortex.Work

open Wake Stroke

local instance : MeasurableSpace Flow := borel Flow
local instance : BorelSpace Flow := ⟨rfl⟩

variable {τ p : ℝ} {o : X} {w : ℝ → Flow}

/-- Multiplication by a continuous compactly supported scalar on L². -/
private theorem multiplier {g : X → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ T : Flow → Flow, Continuous T ∧
      ∀ v : Flow, ⇑(T v) =ᵐ[volume] fun x => g x • v x := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hg
  have h₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hm (v : Flow) : MemLp (fun x => g x • v x) 2 volume := by
    apply ((Lp.memLp v).norm.const_mul C).mono'
      (hg.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v))
    filter_upwards with x
    change ‖g x • v x‖ ≤ C * ‖v x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  let T : Flow → Flow := fun v => (hm v).toLp _
  have he (v : Flow) : ⇑(T v) =ᵐ[volume] fun x => g x • v x := MemLp.coeFn_toLp _
  have hT : LipschitzWith (Real.toNNReal C) T := by
    apply LipschitzWith.of_dist_le'
    intro u v
    rw [dist_eq_norm, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg h₀ (norm_nonneg _)),
      mul_pow, sq_integral, sq_integral, ← integral_const_mul]
    apply integral_mono_ae (norm_integrable (T u - T v))
      ((norm_integrable (u - v)).const_mul (C^2))
    filter_upwards [Lp.coeFn_sub (T u) (T v), Lp.coeFn_sub u v, he u, he v]
      with x ht hd hu hv
    simp only [ht, hd, Pi.sub_apply, hu, hv, ← smul_sub, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) (sq_nonneg _)
  exact ⟨T, hT.continuous, he⟩

/-- Exhaustion by compact cutoffs whose integrals are continuous L² pairings. -/
private theorem cutoff_integral (hw : AEMeasurable w (timeMeasure τ))
    (F : Flow → X → ℝ) (hi : ∀ᵐ t ∂timeMeasure τ, Integrable (F (w t)))
    (hc : ∀ η : X → ℝ, Continuous η → HasCompactSupport η →
      ∃ T : Flow → Flow, Continuous T ∧
        ∀ v : Flow, ∀ᵐ x ∂volume, ⟪T v x, v x⟫_ℝ = η x * F v x) :
    AEMeasurable (fun t => ∫ x, F (w t) x) (timeMeasure τ) := by
  obtain ⟨η, _, _, hη, hlim⟩ := Bumps.exhaustion
  have h (n : ℕ) : AEMeasurable (fun t => ∫ x, η n x * F (w t) x)
      (timeMeasure τ) := by
    obtain ⟨T, hT, he⟩ := hc (η n) (hη n).1.continuous (hη n).2.1
    have hp : Continuous (fun v : Flow => ⟪T v, v⟫_ℝ) := by fun_prop
    apply (hp.measurable.comp_aemeasurable hw).congr
    filter_upwards with t
    change ⟪T (w t), w t⟫_ℝ = _
    rw [L2.inner_def]
    exact integral_congr_ae (he (w t))
  have hl : ∀ᵐ t ∂timeMeasure τ,
      Tendsto (fun n => ∫ x, η n x * F (w t) x) atTop (𝓝 (∫ x, F (w t) x)) := by
    filter_upwards [hi] with t ht
    apply tendsto_integral_of_dominated_convergence _
      (fun n => (hη n).1.continuous.aestronglyMeasurable.mul ht.aestronglyMeasurable)
      ht.norm
    · intro n
      filter_upwards with x
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (η n x)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hη n).2.2.1 x)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [hlim x] with n hn
      rw [Pi.mul_apply, hn.eq_of_nhds, one_mul]
  exact aemeasurable_of_tendsto_metrizable_ae' h hl

/-- Both time measurability conditions for the support-free stroke floor. -/
theorem wake_measurable (hw : AEMeasurable w (timeMeasure τ))
    (hp : 5 / 2 < p)
    (hm : ∀ᵐ t ∂timeMeasure τ, Integrable (momentDensity p o (w t))) (ρ : ℝ) :
    AEMeasurable (fun t => moment p o (w t)) (timeMeasure τ) ∧
    AEMeasurable (fun t => ‖globalImpulse ρ o (w t)‖) (timeMeasure τ) := by
  constructor
  · apply cutoff_integral hw (momentDensity p o) hm
    intro η hη hs
    let r : X → ℝ := fun x => ‖x - o‖ ^ (2*p)
    have hr : Continuous r :=
      (continuous_id.sub continuous_const).norm.rpow_const
        (fun _ => Or.inr (by linarith : 0 ≤ 2*p))
    obtain ⟨T, hT, he⟩ := multiplier (g := η * r) (hη.mul hr) hs.mul_right
    exact ⟨T, hT, fun v => by
      filter_upwards [he v] with x hx
      rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_assoc (η x) (r x) (‖v x‖^2)⟩
  · have hc (i : Axis) : AEMeasurable (fun t => globalImpulse ρ o (w t) i)
        (timeMeasure τ) := by
      have hf : Continuous (rot o i) := by
        unfold rot
        simp only [← CurlTests.crossB_apply]
        fun_prop
      have hi : ∀ᵐ t ∂timeMeasure τ, Integrable (fun x => ⟪rot o i x, w t x⟫_ℝ) := by
        filter_upwards [hm] with t ht
        apply ((absolute hp ht).const_mul ‖unitVec i‖).mono'
          (hf.aestronglyMeasurable.inner (Lp.aestronglyMeasurable (w t)))
        filter_upwards with x
        rw [← mul_assoc]
        exact (norm_inner_le_norm (𝕜 := ℝ) (rot o i x) (w t x)).trans
          (mul_le_mul_of_nonneg_right (cross_bound (unitVec i) (x-o)) (norm_nonneg _))
      have ha : AEMeasurable (fun t => ∫ x, ⟪rot o i x, w t x⟫_ℝ)
          (timeMeasure τ) := by
        apply cutoff_integral hw (fun v x => ⟪rot o i x, v x⟫_ℝ) hi
        intro η hη hs
        have hg : MemLp (fun x => η x • rot o i x) 2 volume :=
          (hη.smul hf).memLp_of_hasCompactSupport (hs.smul_right (f' := rot o i))
        let g : Flow := hg.toLp _
        have he : ⇑g =ᵐ[volume] fun x => η x • rot o i x := MemLp.coeFn_toLp _
        exact ⟨fun _ => g, continuous_const, fun v => by
          filter_upwards [he] with x hx
          rw [hx, real_inner_smul_left]⟩
      apply (ha.const_mul (ρ / 2)).congr
      filter_upwards [hm] with t ht
      exact ((impulse_pairing (absolute hp ht) ρ (unitVec i)).symm.trans
        (real_inner_comm _ _)).trans (unit_inner _ i)
    have hsq : AEMeasurable (fun t => ‖globalImpulse ρ o (w t)‖^2)
        (timeMeasure τ) := by
      simp only [Radial.norm_sq_eq_sum_three]
      exact (((hc 0).pow_const (2 : ℕ)).add ((hc 1).pow_const (2 : ℕ))).add
        ((hc 2).pow_const (2 : ℕ))
    apply (Real.continuous_sqrt.measurable.comp_aemeasurable hsq).congr
    exact ae_of_all _ fun t => Real.sqrt_sq (norm_nonneg (globalImpulse ρ o (w t)))

end Vortex.Work
end
