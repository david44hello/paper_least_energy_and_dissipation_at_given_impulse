-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.WakeDivergence
public import Vortex.Exhaustion

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Ball

open WakeDivergence

private theorem tendsto_rotation {R : ℝ} (hr : 0 < R) (o b x : X)
    (hx : ‖x-o‖ ≠ R) :
    Tendsto (fun n : ℕ => Wake.profileAt ((n : ℝ) + 3) R 1 o b x) atTop
      (𝓝 ((Metric.ball o R).indicator (fun y => cross b (y-o)) x)) := by
  have hn : Tendsto (fun n : ℕ => 2 * (n + 3)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun k => ⟨k, fun n h => by omega⟩
  have he (n : ℕ) : 2 * ((n : ℝ) + 3) = ((2 * (n + 3) : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  simp only [Wake.profileAt, Wake.weight, he, Real.rpow_natCast]
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  rcases lt_or_gt_of_ne hx with h | h
  · have hi : x ∈ Metric.ball o R := by rwa [Metric.mem_ball, dist_eq_norm]
    rw [Set.indicator_of_mem hi]
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (norm_nonneg (x-o)) hr.le) ((div_lt_one hr).mpr h)).comp hn
    have hv := (h1.div (h1.add ht) (by simp)).smul_const (cross b (x-o))
    rw [add_zero, div_one, one_smul] at hv
    exact hv
  · have ho : x ∉ Metric.ball o R := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact h.le.not_gt
    rw [Set.indicator_of_notMem ho]
    have hb : 1 < ‖x-o‖ / R := by rwa [lt_div_iff₀ hr, one_mul]
    have ht : Tendsto (fun n : ℕ => 1 + (‖x-o‖ / R) ^ (2 * (n + 3) : ℕ))
        atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
        ((tendsto_pow_atTop_atTop_of_one_lt hb).comp hn)
    simpa only [zero_smul] using (h1.div_atTop ht).smul_const (cross b (x-o))

theorem rotation_sol {R : ℝ} (hr : 0 < R) (o b : X) {w : Flow}
    (hw : ⇑w =ᵐ[volume] (Metric.ball o R).indicator (fun x => cross b (x-o))) :
    w ∈ sol := by
  suffices hs : gradients ≤ (innerSL ℝ w).ker from
    (Submodule.mem_orthogonal' gradients w).mpr fun g hg => hs hg
  rw [gradients, Submodule.span_le]
  rintro g ⟨φ, hφ, hc, hg⟩
  change ⟪w,g⟫_ℝ = 0
  rw [real_inner_comm, L2.inner_def]
  let f (n : ℕ) := Wake.profileAt ((n : ℝ) + 3) R 1 o b
  have hp (n : ℕ) : 5 / 2 < (n : ℝ) + 3 := by
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hf (n : ℕ) : ContDiff ℝ 1 (f n) := contDiff_profileAt (hp n) hr 1 o b
  have hz (n : ℕ) : (∫ x, ⟪grad φ x,f n x⟫_ℝ) = 0 := by
    rw [integral_inner_grad (hf n) (hφ.of_le (by simp)) hc]
    simp [f, div_profileAt (hp n) hr]
  have hgrad : Continuous (grad φ) := by
    have hd := hφ.continuous_fderiv (by simp)
    unfold grad
    fun_prop
  have hk : HasCompactSupport (fun x => ‖grad φ x‖) := by
    let G (L : X →L[ℝ] ℝ) : X := WithLp.toLp 2 (fun i => L (unitVec i))
    change HasCompactSupport ((fun L => ‖G L‖) ∘ fderiv ℝ φ)
    apply (hc.fderiv ℝ).comp_left
    exact (norm_zero : ‖(0 : X)‖ = 0)
  have hrot : Continuous (fun x : X => cross b (x-o)) := by
    simp only [← CurlTests.crossB_apply]
    fun_prop
  let B (x : X) := ‖grad φ x‖ * ‖cross b (x-o)‖
  have hB : Integrable B volume :=
    (hgrad.norm.mul hrot.norm).integrable_of_hasCompactSupport hk.mul_right
  have hbound (n : ℕ) (x : X) : ‖f n x‖ ≤ ‖cross b (x-o)‖ := by
    have hd := Wake.weight_pos ((n : ℝ) + 3) hr o x
    simp only [f, Wake.profileAt, norm_smul]
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one hd.le)]
    apply mul_le_of_le_one_left (norm_nonneg (cross b (x-o)))
    rw [div_le_one₀ hd, Wake.weight]
    exact le_add_of_nonneg_right (by positivity)
  have hm (n : ℕ) :
      AEStronglyMeasurable (fun x => ⟪grad φ x,f n x⟫_ℝ) volume :=
    hgrad.aestronglyMeasurable.inner (hf n).continuous.aestronglyMeasurable
  have hlim : Tendsto (fun n => ∫ x, ⟪grad φ x,f n x⟫_ℝ) atTop
      (𝓝 (∫ x, ⟪g x,w x⟫_ℝ)) := by
    apply tendsto_integral_of_dominated_convergence B hm hB
    · exact fun n => ae_of_all volume fun x =>
        (norm_inner_le_norm (𝕜 := ℝ) (grad φ x) (f n x)).trans
          (mul_le_mul_of_nonneg_left (hbound n x) (norm_nonneg (grad φ x)))
    · filter_upwards [hg, hw, MeasureCurl.off_sphere o hr] with x hgx hwx hx
      rw [hgx, hwx]
      exact tendsto_const_nhds.inner (tendsto_rotation hr o b x hx)
  exact tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
    (Eventually.of_forall hz)

end Vortex.Ball
end
