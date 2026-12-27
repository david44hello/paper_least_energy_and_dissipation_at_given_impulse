-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.BallModes
public import Vortex.MeanZero
public import Vortex.WakeDivergence

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Region

private def gap (R : ℝ) (x : X) : ℝ := R ^ 2 - ‖x‖ ^ 2

private theorem gap_smooth (R : ℝ) : ContDiff ℝ ∞ (gap R) :=
  (contDiff_const (c := R ^ 2)).sub (contDiff_norm_sq ℝ)

/-- Tangency makes the directional derivative of the defining function
vanish at least linearly in the distance to the sphere. -/
private theorem normal_bound {R : ℝ} (hr : 0 < R) {f : X → X}
    (hf : ContDiff ℝ 1 f) (ht : ∀ x, ‖x‖ = R → ⟪f x,x⟫_ℝ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖x‖ < R →
      ‖fderiv ℝ (gap R) x (f x)‖ ≤ C * gap R x := by
  let g (x : X) := fderiv ℝ (gap R) x (f x)
  have hg : ContDiff ℝ 1 g := by
    have h : ContDiff ℝ 1 (fderiv ℝ (gap R)) :=
      (contDiff_infty_iff_fderiv.mp (gap_smooth R)).2.of_le (by simp)
    exact h.clm_apply hf
  have ge (x : X) : g x = -(2 * ⟪f x,x⟫_ℝ) := by
    unfold g gap
    rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (R ^ 2)).fderiv]
    simp [two_smul, two_mul, real_inner_comm x (f x)]
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp [mem_closedBall, hr.le]))
  apply Exists.intro (K / R)
  apply And.intro (div_nonneg hK₀ hr.le)
  intro x hx
  change ‖g x‖ ≤ K / R * (R ^ 2 - ‖x‖ ^ 2)
  by_cases h : x = 0
  · subst x
    simpa [ge] using mul_nonneg (div_nonneg hK₀ hr.le) (sq_nonneg R)
  have hp := norm_pos_iff.mpr h
  let a := R / ‖x‖
  have ha : 1 ≤ a := (one_le_div₀ hp).mpr hx.le
  have e : a * ‖x‖ = R := div_mul_cancel₀ _ hp.ne'
  have hy : ‖a • x‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ha), e]
  have hd : ‖a • x - x‖ = R - ‖x‖ := by
    rw [show a • x - x = (a - 1) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha), sub_mul, one_mul, e]
  have hL : ‖g (a • x) - g x‖ ≤ K * ‖a • x - x‖ := by
    apply (convex_closedBall (0 : X) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg.differentiable (by simp) z) hK
    all_goals simp only [mem_closedBall, dist_zero_right, hy, hx.le, le_refl]
  have hz : g (a • x) = 0 := by rw [ge, ht _ hy, mul_zero, neg_zero]
  rw [hz, zero_sub, norm_neg, hd] at hL
  apply hL.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith only [mul_nonneg (mul_nonneg hK₀ (norm_nonneg x)) (sub_nonneg.mpr hx.le)]

/-- A smooth step with uniformly bounded value and weighted derivative. -/
private theorem cutoff_step :
    ∃ (χ : ℝ → ℝ) (A B : ℝ), ContDiff ℝ 1 χ ∧
      (∀ t : ℝ, t ≤ 0 → χ t = 0 ∧ deriv χ t = 0) ∧
      (∀ t : ℝ, 1 ≤ t → χ t = 1 ∧ deriv χ t = 0) ∧
      ∀ t : ℝ, 0 ≤ t → ‖χ t‖ ≤ A ∧ ‖deriv χ t‖ * t ≤ B := by
  have hd : Disjoint (Set.Iic (0 : ℝ)) (Set.Ici 1) :=
    Set.disjoint_left.mpr fun t h k =>
      zero_lt_one.not_ge ((show (1 : ℝ) ≤ t from k).trans h)
  obtain ⟨χ,h₀,h₁,_⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (modelWithCornersSelf ℝ ℝ)
      (n := ⊤) isClosed_Iic isClosed_Ici hd
  have hs : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contMDiff.contDiff
  have hχ : ContDiff ℝ 1 (χ : ℝ → ℝ) := hs.of_le (by simp)
  have flat {t c : ℝ} (he : (χ : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => c) :
      χ t = c ∧ deriv (χ : ℝ → ℝ) t = 0 :=
    ⟨he.eq_of_nhds, ((hasDerivAt_const t c).congr_of_eventuallyEq he).deriv⟩
  have low (t : ℝ) (ht : t ≤ 0) : χ t = 0 ∧ deriv (χ : ℝ → ℝ) t = 0 :=
    flat (h₀.filter_mono (nhds_le_nhdsSet (show t ∈ Set.Iic (0 : ℝ) from ht)))
  have high (t : ℝ) (ht : 1 ≤ t) : χ t = 1 ∧ deriv (χ : ℝ → ℝ) t = 0 :=
    flat (h₁.filter_mono (nhds_le_nhdsSet (show t ∈ Set.Ici (1 : ℝ) from ht)))
  have hI : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨A,hA⟩ := hI.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨B,hB⟩ := hI.exists_bound_of_continuousOn (hχ.continuous_deriv le_rfl).continuousOn
  exact ⟨χ, max 1 A, B, hχ, low, high, fun t ht => by
    rcases le_total t 1 with h | h
    · exact ⟨(hA t ⟨ht,h⟩).trans (le_max_right _ _),
        (mul_le_of_le_one_right (norm_nonneg _) h).trans (hB t ⟨ht,h⟩)⟩
    · rw [(high t h).1, (high t h).2, norm_one, norm_zero, zero_mul]
      exact ⟨le_max_left _ _, (norm_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)⟩⟩

private theorem ball_pairing (o : X) {R : ℝ} (hr : 0 < R)
    {f : X → X} (hf : ContDiff ℝ 1 f) (hd : ∀ x, Swirl.div f x = 0)
    (ht : ∀ x, ‖x‖ = R → ⟪f x,x⟫_ℝ = 0)
    {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x in ball o R, ⟪grad φ x,f (x-o)⟫_ℝ) = 0 := by
  obtain ⟨χ,A,B,hχ,h₀,h₁,hbound⟩ := cutoff_step
  obtain ⟨C,hC₀,hC⟩ := normal_bound hr hf ht
  let F (x : X) := f (x-o)
  let q (x : X) := gap R (x-o)
  have hs : ContDiff ℝ 1 (fun x : X => x-o) := contDiff_id.sub contDiff_const
  have hF : ContDiff ℝ 1 F := hf.comp hs
  have hq : ContDiff ℝ 1 q := ((gap_smooth R).of_le (by simp)).comp hs
  have hm : MeasurableSet (ball o R) := measurableSet_ball
  have hmem (x : X) : x ∈ ball o R ↔ 0 < q x := by
    simp only [mem_ball, dist_eq_norm, q, gap, sub_pos, sq_lt_sq₀ (norm_nonneg _) hr.le]
  have hdiv (x : X) : WakeDivergence.div F x = 0 := by
    unfold WakeDivergence.div F
    rw [fderiv_comp_sub]
    exact hd (x-o)
  let ψ (n : ℕ) := (χ ∘ fun y => (n : ℝ) * q y) * φ
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) :=
    (hχ.comp ((contDiff_const (c := (n : ℝ))).mul hq)).mul hφ
  have hp (n : ℕ) (x : X) :
      ⟪grad (ψ n) x,F x⟫_ℝ = χ (n * q x) * ⟪grad φ x,F x⟫_ℝ +
        φ x * (deriv χ (n * q x) * (n * fderiv ℝ q x (F x))) := by
    rw [MeanZero.grad_pair, MeanZero.grad_pair]
    have h := (hχ.differentiable (by simp) ((n : ℝ) * q x)).hasDerivAt.comp_hasFDerivAt
      (f := fun y => (n : ℝ) * q y) x
      ((hq.differentiable (by simp) x).hasFDerivAt.const_mul (n : ℝ))
    exact congrArg (fun L : X →L[ℝ] ℝ => L (F x))
      (h.mul (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
  have hz (n : ℕ) : (∫ x in ball o R, ⟪grad (ψ n) x,F x⟫_ℝ) = 0 := by
    calc
      _ = ∫ x, ⟪grad (ψ n) x,F x⟫_ℝ := by
        rw [← integral_indicator hm]
        apply integral_congr_ae
        apply ae_of_all
        intro x
        by_cases hx : x ∈ ball o R
        · exact Set.indicator_of_mem hx _
        have hn := le_of_not_gt (mt (hmem x).mpr hx)
        obtain ⟨e,d⟩ := h₀ _ (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hn)
        simp only [Set.indicator_of_notMem hx, hp, e, d, zero_mul, mul_zero, add_zero]
      _ = 0 := by
        have hk : HasCompactSupport (ψ n) := hc.mul_left
        rw [WakeDivergence.integral_inner_grad hF (hψ n) hk]
        simp [hdiv]
  have hcont (u : X → ℝ) (hu : ContDiff ℝ 1 u) :
      Continuous (fun x => ⟪grad u x,F x⟫_ℝ) := by
    simp_rw [MeanZero.grad_pair]
    exact (hu.continuous_fderiv (by simp)).clm_apply hF.continuous
  let bound (x : X) := A * ‖⟪grad φ x,F x⟫_ℝ‖ + ‖φ x‖ * (C * B)
  have hb : Continuous bound :=
    (continuous_const.mul (hcont φ hφ).norm).add (hφ.continuous.norm.mul continuous_const)
  have hi : Integrable bound (volume.restrict (ball o R)) :=
    (hb.continuousOn.integrableOn_compact (isCompact_closedBall o R)).mono_set
      ball_subset_closedBall
  have hlim : Tendsto (fun n => ∫ x in ball o R, ⟪grad (ψ n) x,F x⟫_ℝ)
      atTop (𝓝 (∫ x in ball o R, ⟪grad φ x,F x⟫_ℝ)) := by
    apply tendsto_integral_of_dominated_convergence bound
    · exact fun n => (hcont _ (hψ n)).aestronglyMeasurable
    · exact hi
    · intro n
      filter_upwards [ae_restrict_mem hm] with x hx
      have hn : 0 ≤ (n : ℝ) * q x :=
        mul_nonneg (Nat.cast_nonneg _) ((hmem x).mp hx).le
      obtain ⟨hA,hB⟩ := hbound _ hn
      have he : ‖fderiv ℝ q x (F x)‖ ≤ C * q x := by
        unfold q F
        rw [fderiv_comp_sub]
        exact hC _ (by simpa [mem_ball, dist_eq_norm] using hx)
      rw [hp]
      unfold bound
      apply (norm_add_le _ _).trans
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
        calc
          _ ≤ ‖deriv χ (n * q x)‖ * (n * (C * q x)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)) (norm_nonneg _)
          _ = C * (‖deriv χ (n * q x)‖ * (n * q x)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hB hC₀
    · filter_upwards [ae_restrict_mem hm] with x hx
      have h := (hmem x).mp hx
      obtain ⟨N,hN⟩ := exists_nat_gt (1 / q x)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnx : 1 ≤ (n : ℝ) * q x :=
        ((div_lt_iff₀ h).mp (hN.trans_le (Nat.cast_le.mpr hn))).le
      rw [hp, (h₁ _ hnx).1, (h₁ _ hnx).2, one_mul, zero_mul, mul_zero, add_zero]
  exact tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
    (Eventually.of_forall hz)

/-- The zero extension of a divergence-free C¹ field tangent to the
sphere is distributionally divergence-free. -/
theorem ball_green (o : X) {R : ℝ} (hr : 0 < R) : BallGreen o R := by
  intro f hf hd ht w hw
  have h : gradients ≤ (Submodule.span ℝ {w})ᗮ := by
    unfold gradients
    apply Submodule.span_le.mpr
    rintro g ⟨φ,hφ,hc,hg⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    rw [L2.inner_def, ← ball_pairing o hr hf hd ht hφ₁ hc,
      ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [hg,hw] with x hx hy
    by_cases hmem : x ∈ ball o R <;> simp [hx,hy,hmem]
  exact (Submodule.mem_orthogonal gradients w).mpr fun g hg =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h hg)

end Vortex.Region
end
