-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Radial

@[expose] public section
noncomputable section

open Real Set MeasureTheory

namespace Vortex.Gaussian

def J (x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..x, r ^ 2 * Real.exp (-r ^ 2 / 2)

def captured (x : ℝ) : ℝ :=
  12 / Real.sqrt π * J x ^ 2 / x ^ 3

def H (x : ℝ) : ℝ :=
  2 * x ^ 3 * Real.exp (-x ^ 2 / 2) - 3 * J x

theorem hasDerivAt_J (x : ℝ) :
    HasDerivAt J (x ^ 2 * Real.exp (-x ^ 2 / 2)) x := by
  have hc : Continuous (fun r : ℝ => r ^ 2 * Real.exp (-r ^ 2 / 2)) := by
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma gaussian_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
      (Real.exp (-x ^ 2 / 2) * (-x)) x := by
  have hd : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
    convert (hasDerivAt_pow 2 x).neg.div_const 2 using 1; norm_num; ring
  exact (Real.hasDerivAt_exp (-x ^ 2 / 2)).comp x hd

theorem hasDerivAt_H (x : ℝ) :
    HasDerivAt H (x ^ 2 * Real.exp (-x ^ 2 / 2) * (3 - 2 * x ^ 2)) x := by
  unfold H
  convert (((hasDerivAt_pow 3 x).const_mul 2).mul (gaussian_deriv x)).sub
    ((hasDerivAt_J x).const_mul 3) using 1; norm_num; ring

theorem hasDerivAt_captured {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt captured (12 / Real.sqrt π * J x / x ^ 4 * H x) x := by
  have hπ : Real.sqrt π ≠ 0 := by positivity
  unfold captured H
  convert (((hasDerivAt_J x).pow 2).const_mul (12 / Real.sqrt π)).div
    (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx) using 1
  norm_num
  field_simp [hx, hπ]

/-- A polynomial comparison gives both positivity of `J` and a finite point
where `H` is negative. -/
private lemma J_lower {x : ℝ} (hx : 0 < x) :
    (5 * x ^ 3 + x ^ 5) * Real.exp (-x ^ 2 / 2) < 15 * J x := by
  let f (t : ℝ) := 15 * J t - (5 * t ^ 3 + t ^ 5) * Real.exp (-t ^ 2 / 2)
  have hd (t : ℝ) : HasDerivAt f (t ^ 6 * Real.exp (-t ^ 2 / 2)) t := by
    have hp := ((hasDerivAt_pow 3 t).const_mul 5).add (hasDerivAt_pow 5 t)
    unfold f
    convert ((hasDerivAt_J t).const_mul 15).sub (hp.mul (gaussian_deriv t))
      using 1; norm_num; ring
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro t ht
    change 0 < t at ht
    rw [(hd t).deriv]
    positivity
  have h : f 0 < f x := hm le_rfl hx.le hx
  rw [show f 0 = 0 by simp [f, J]] at h
  exact sub_pos.mp h

theorem J_pos {x : ℝ} (hx : 0 < x) : 0 < J x := by
  have h : 0 < 15 * J x := lt_trans (by positivity) (J_lower hx)
  linarith

private lemma factor_pos {x : ℝ} (hx : 0 < x) :
    0 < 12 / Real.sqrt π * J x / x ^ 4 := by
  have hJ := J_pos hx
  positivity

theorem stationary_iff {x : ℝ} (hx : 0 < x) :
    deriv captured x = 0 ↔ 2 * x ^ 3 * Real.exp (-x ^ 2 / 2) = 3 * J x := by
  rw [(hasDerivAt_captured hx.ne').deriv, mul_eq_zero,
    or_iff_right (factor_pos hx).ne', H, sub_eq_zero]

private lemma exists_crossing :
    ∃ x : ℝ, 0 < x ∧ H x = 0 ∧
      (∀ y : ℝ, 0 < y → y < x → 0 < H y) ∧
      (∀ y : ℝ, x < y → H y < 0) := by
  let a := Real.sqrt (3 / 2)
  have ha : 0 < a := by unfold a; positivity
  have ha2 : a ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hc : Continuous H :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_H t).continuousAt
  have up : StrictMonoOn H (Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 a) hc.continuousOn
    rw [interior_Icc]
    rintro t ⟨ht, hta⟩
    rw [(hasDerivAt_H t).deriv]
    exact mul_pos (by positivity)
      (by linarith only [ha2, (sq_lt_sq₀ ht.le ha.le).mpr hta])
  have down : StrictAntiOn H (Ici a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici a) hc.continuousOn
    rw [interior_Ici]
    intro t ht
    change a < t at ht
    have ht0 := ha.trans ht
    rw [(hasDerivAt_H t).deriv]
    exact mul_neg_of_pos_of_neg (by positivity)
      (by linarith only [ha2, (sq_lt_sq₀ ha.le ht0.le).mpr ht])
  have hp (t : ℝ) (ht : 0 < t) (hta : t ≤ a) : 0 < H t := by
    have h : H 0 < H t := up ⟨le_rfl, ha.le⟩ ⟨ht.le, hta⟩ ht
    rwa [show H 0 = 0 by simp [H, J]] at h
  have h3 : H 3 < 0 := by
    unfold H
    linarith only [J_lower (x := 3) (by norm_num),
      Real.exp_pos (-(3 : ℝ) ^ 2 / 2)]
  have ha3 : a ≤ 3 := by nlinarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' ha3 hc.continuousOn
    (show (0 : ℝ) ∈ Icc (H 3) (H a) from ⟨h3.le, (hp a ha le_rfl).le⟩)
  have hl (y : ℝ) (hy : 0 < y) (hyx : y < x) : 0 < H y := by
    rcases le_total y a with h | h
    · exact hp y hy h
    · rw [← he]
      exact down h hx.1 hyx
  have hr (y : ℝ) (hxy : x < y) : H y < 0 :=
    (down hx.1 (hx.1.trans hxy.le) hxy).trans_eq he
  exact ⟨x, ha.trans_le hx.1, he, hl, hr⟩

/-- The stationary equation has exactly one positive solution. -/
theorem existsUnique_stationary :
    ∃! x : ℝ, 0 < x ∧ 2 * x ^ 3 * Real.exp (-x ^ 2 / 2) = 3 * J x := by
  obtain ⟨x, hx, he, hl, hr⟩ := exists_crossing
  apply ExistsUnique.intro x
  · exact ⟨hx, sub_eq_zero.mp he⟩
  rintro y ⟨hy, hy'⟩
  have hz : H y = 0 := sub_eq_zero.mpr hy'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hl y hy h).ne' hz
  · exact (hr y h).ne hz

/-- The positive stationary radius strictly maximizes the captured fraction. -/
theorem captured_lt_of_stationary {x y : ℝ} (hx : 0 < x)
    (he : 2 * x ^ 3 * Real.exp (-x ^ 2 / 2) = 3 * J x)
    (hy : 0 < y) (hne : y ≠ x) : captured y < captured x := by
  obtain ⟨z, hz, hz0, hl, hr⟩ := exists_crossing
  have hzx : z = x :=
    existsUnique_stationary.unique ⟨hz, sub_eq_zero.mp hz0⟩ ⟨hx, he⟩
  subst z
  have hc (t : ℝ) (ht : 0 < t) : ContinuousAt captured t :=
    (hasDerivAt_captured ht.ne').continuousAt
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : StrictMonoOn captured (Ioc 0 x) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc 0 x)
      · exact fun t ht => (hc t ht.1).continuousWithinAt
      rw [interior_Ioc]
      rintro t ⟨ht, htx⟩
      rw [(hasDerivAt_captured ht.ne').deriv]
      exact mul_pos (factor_pos ht) (hl t ht htx)
    exact hm ⟨hy, h.le⟩ ⟨hx, le_rfl⟩ h
  · have hm : StrictAntiOn captured (Ici x) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici x)
      · exact fun t ht => (hc t (hx.trans_le ht)).continuousWithinAt
      rw [interior_Ici]
      intro t ht
      change x < t at ht
      have ht0 := hx.trans ht
      rw [(hasDerivAt_captured ht0.ne').deriv]
      exact mul_neg_of_pos_of_neg (factor_pos ht0) (hr t ht)
    exact hm le_rfl h.le h

end Vortex.Gaussian
end
