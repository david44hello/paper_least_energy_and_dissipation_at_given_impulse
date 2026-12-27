-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Imports

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex

abbrev Euclid3 := EuclideanSpace ℝ (Fin 3)

def wakeProfile (p R c : ℝ) (b : Euclid3) (x : Euclid3) : Euclid3 :=
  (c / (1 + (‖x‖/R)^(2*p))) • WithLp.toLp 2 (crossProduct b.ofLp x.ofLp)

private def crossLinear (b : Euclid3) : Euclid3 →ₗ[ℝ] Euclid3 where
  toFun x := WithLp.toLp 2 (crossProduct b.ofLp x.ofLp)
  map_add' x y := by
    ext i
    simp
  map_smul' r x := by
    ext i
    simp

private def crossCLM (b : Euclid3) : Euclid3 →L[ℝ] Euclid3 :=
  (crossLinear b).toContinuousLinearMap

private lemma crossCLM_apply (b x : Euclid3) :
    crossCLM b x = WithLp.toLp 2 (crossProduct b.ofLp x.ofLp) := by
  simp [crossCLM, crossLinear]

private def innerSmulRightInner (x : Euclid3) : Euclid3 →L[ℝ] (Euclid3 →L[ℝ] Euclid3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (innerSL ℝ x).smulRight y
      map_add' := fun y₁ y₂ => by
        ext v
        simp [smul_add]
      map_smul' := fun r y => by
        ext v
        simp
        ring }

private def innerSmulRightBilin : Euclid3 →L[ℝ] Euclid3 →L[ℝ] (Euclid3 →L[ℝ] Euclid3) :=
  LinearMap.toContinuousLinearMap
    { toFun := innerSmulRightInner
      map_add' := fun x₁ x₂ => by
        ext y v
        simp [innerSmulRightInner, add_smul]
      map_smul' := fun r x => by
        ext y v
        simp [innerSmulRightInner, smul_smul] }

private lemma innerSmulRightBilin_apply (x y : Euclid3) :
    innerSmulRightBilin x y = (innerSL ℝ x).smulRight y := by
  simp [innerSmulRightBilin, innerSmulRightInner]

private lemma contDiffAt_norm_rpow (a : ℝ) (x : Euclid3) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Euclid3 => ‖y‖ ^ a) x := by
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hev : ∀ᶠ y in 𝓝 x, 0 < ‖y‖ ^ 2 :=
    (continuous_norm.pow 2).continuousAt.eventually (Ioi_mem_nhds hpos)
  have heq : (fun y : Euclid3 => ‖y‖ ^ a) =ᶠ[𝓝 x]
      (fun y : Euclid3 => Real.exp (Real.log (‖y‖ ^ 2) * (a / 2))) :=
    hev.mono fun y hy => by
      dsimp only
      rw [← Real.rpow_def_of_pos hy, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg y)]
      congr 1
      ring
  have hsmooth : ContDiffAt ℝ ∞
      (fun y : Euclid3 => Real.exp (Real.log (‖y‖ ^ 2) * (a / 2))) x :=
    (((contDiff_norm_sq ℝ).contDiffAt.log hpos.ne').mul contDiffAt_const).exp
  exact hsmooth.congr_of_eventuallyEq heq

private lemma hasFDerivAt_norm_sq_real (x : Euclid3) :
    HasFDerivAt (fun y : Euclid3 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsub : (fun h : Euclid3 => ‖x + h‖ ^ 2 - ‖x‖ ^ 2 - ((2 : ℝ) • innerSL ℝ x) h) =
      fun h : Euclid3 => ‖h‖ ^ 2 := by
    funext h
    rw [norm_add_sq_real]
    simp
    ring
  rw [hsub, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : Euclid3) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma hasFDerivAt_norm_rpow_two_mul {p : ℝ} (hp : 1 < p) (x : Euclid3) :
    HasFDerivAt (fun y : Euclid3 => ‖y‖ ^ (2 * p))
      ((2 * p * ‖x‖ ^ (2 * p - 2)) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : Euclid3 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    hasFDerivAt_norm_sq_real x
  have h2 : HasDerivAt (fun t : ℝ => t ^ p) (p * (‖x‖ ^ 2) ^ (p - 1)) (‖x‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inr hp.le)
  have hcomp := h2.comp_hasFDerivAt x h1
  have hfun : (fun t : ℝ => t ^ p) ∘ (fun y : Euclid3 => ‖y‖ ^ 2) =
      fun y : Euclid3 => ‖y‖ ^ (2 * p) := by
    funext y
    simp only [Function.comp_apply]
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg y)]
  have hderiv : (p * (‖x‖ ^ 2) ^ (p - 1)) • ((2 : ℝ) • innerSL ℝ x) =
      (2 * p * ‖x‖ ^ (2 * p - 2)) • innerSL ℝ x := by
    rw [smul_smul]
    congr 1
    have hpow : (‖x‖ ^ 2) ^ (p - 1) = ‖x‖ ^ (2 * p - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x)]
      congr 1
      ring
    rw [hpow]
    ring
  rw [hfun, hderiv] at hcomp
  exact hcomp

private lemma posHom_norm_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : ℝ} (h0 : f 0 = 0)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : E, f (t • x) = t ^ a • f x)
    (hcont : ∀ x : E, x ≠ 0 → ContinuousAt f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖f x‖ ≤ C * ‖x‖ ^ a := by
  have hcontS : ContinuousOn (fun u : E => ‖f u‖) (Metric.sphere 0 1) := fun u hu => by
    have hu0 : u ≠ 0 := by
      intro h
      simp [h] at hu
    exact (hcont u hu0).norm.continuousWithinAt
  have hK : IsCompact ((fun u : E => ‖f u‖) '' Metric.sphere 0 1) :=
    (isCompact_sphere (0 : E) 1).image_of_continuousOn hcontS
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [h0, norm_zero]
    exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) a)
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : E := ‖x‖⁻¹ • x
    have huS : u ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    have hxu : ‖x‖ • u = x := by
      simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
    have hfx : f x = ‖x‖ ^ a • f u := by
      simpa [hxu] using hhom ‖x‖ hr u
    rw [hfx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.le a)]
    have hfu : ‖f u‖ ≤ max C₀ 0 := le_trans (hC₀ ⟨u, huS, rfl⟩) (le_max_left _ _)
    calc ‖x‖ ^ a * ‖f u‖ ≤ ‖x‖ ^ a * max C₀ 0 :=
          mul_le_mul_of_nonneg_left hfu (Real.rpow_nonneg hr.le a)
      _ = max C₀ 0 * ‖x‖ ^ a := mul_comm _ _

private lemma posHom_hasFDerivAt_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : ℝ} (ha : 1 < a) (h0 : f 0 = 0)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : E, f (t • x) = t ^ a • f x)
    (hcont : ∀ x : E, x ≠ 0 → ContinuousAt f x) :
    HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  obtain ⟨C, _, hbound⟩ := posHom_norm_bound h0 hhom hcont
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsub : (fun h : E => f (0 + h) - f 0 - (0 : E →L[ℝ] F) h) = f := by
    funext h
    simp [h0]
  rw [hsub, Asymptotics.isLittleO_iff]
  intro c hc
  have ha1 : 0 < a - 1 := by linarith
  have hcont_g : Continuous (fun h : E => C * ‖h‖ ^ (a - 1)) :=
    continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr ha1.le))
  have htend : Filter.Tendsto (fun h : E => C * ‖h‖ ^ (a - 1)) (𝓝 0) (𝓝 0) :=
    hcont_g.tendsto' 0 0 (by simp [Real.zero_rpow ha1.ne'])
  filter_upwards [htend.eventually (Iio_mem_nhds hc)] with h hh
  have hh' : C * ‖h‖ ^ (a - 1) < c := hh
  have hpow : ‖h‖ ^ a = ‖h‖ ^ (a - 1) * ‖h‖ := by
    by_cases h0' : h = 0
    · subst h0'
      rw [norm_zero, Real.zero_rpow (by linarith), Real.zero_rpow ha1.ne', zero_mul]
    · calc ‖h‖ ^ a = ‖h‖ ^ ((a - 1) + 1) := by congr 1; ring
        _ = ‖h‖ ^ (a - 1) * ‖h‖ ^ (1 : ℝ) := Real.rpow_add (norm_pos_iff.mpr h0') _ _
        _ = ‖h‖ ^ (a - 1) * ‖h‖ := by rw [Real.rpow_one]
  calc ‖f h‖ ≤ C * ‖h‖ ^ a := hbound h
    _ = (C * ‖h‖ ^ (a - 1)) * ‖h‖ := by rw [hpow]; ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh'.le (norm_nonneg h)

private lemma posHom_fderiv_hom {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : ℝ} (hdiff : Differentiable ℝ f)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : E, f (t • x) = t ^ a • f x) :
    ∀ t : ℝ, 0 < t → ∀ x : E, fderiv ℝ f (t • x) = t ^ (a - 1) • fderiv ℝ f x := by
  intro t ht x
  have h1 : HasFDerivAt (fun y => f (t • y))
      ((fderiv ℝ f (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x :=
    (hdiff (t • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  have h2 : HasFDerivAt (fun y => t ^ a • f y) (t ^ a • fderiv ℝ f x) x :=
    (hdiff x).hasFDerivAt.const_smul (t ^ a)
  have heq_fun : (fun y => f (t • y)) = (fun y => t ^ a • f y) :=
    funext (hhom t ht)
  rw [heq_fun] at h1
  have huniq := h1.unique h2
  have hcomp : (fderiv ℝ f (t • x)).comp (t • ContinuousLinearMap.id ℝ E) =
      t • fderiv ℝ f (t • x) := by
    ext v
    simp
  rw [hcomp] at huniq
  have hpow : t⁻¹ * t ^ a = t ^ (a - 1) := by
    rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv, mul_comm]
  calc fderiv ℝ f (t • x)
      = t⁻¹ • (t • fderiv ℝ f (t • x)) := by
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    _ = t⁻¹ • (t ^ a • fderiv ℝ f x) := by rw [huniq]
    _ = (t⁻¹ * t ^ a) • fderiv ℝ f x := by rw [smul_smul]
    _ = t ^ (a - 1) • fderiv ℝ f x := by rw [hpow]

private lemma contDiff_of_posHom {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : E → F} {a : ℝ},
      (k : ℝ) < a → f 0 = 0 →
      (∀ t : ℝ, 0 < t → ∀ x : E, f (t • x) = t ^ a • f x) →
      (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ f x) →
      ContDiff ℝ (k : ℕ) f := by
  intro k
  induction k with
  | zero =>
    intro F _ _ _ f a ha h0 hhom hsmooth
    rw [Nat.cast_zero] at ha
    have hcont_ne : ∀ x : E, x ≠ 0 → ContinuousAt f x :=
      fun x hx => (hsmooth x hx).continuousAt
    obtain ⟨C, _, hbound⟩ := posHom_norm_bound h0 hhom hcont_ne
    have hcont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
        have hcont_g : Continuous (fun y : E => C * ‖y‖ ^ a) :=
          continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr ha.le))
        have htend : Filter.Tendsto (fun y : E => C * ‖y‖ ^ a) (𝓝 0) (𝓝 0) :=
          hcont_g.tendsto' 0 0 (by simp [Real.zero_rpow ha.ne'])
        exact squeeze_zero (fun y => norm_nonneg (f y)) hbound htend
      · exact hcont_ne x hx
    rw [Nat.cast_zero]
    exact contDiff_zero.mpr hcont
  | succ k ih =>
    intro F _ _ _ f a ha h0 hhom hsmooth
    have ha1 : 1 < a := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [Nat.cast_succ] at ha
      linarith
    have ha_sub : (k : ℝ) < a - 1 := by
      rw [Nat.cast_succ] at ha
      linarith
    have hcont_ne : ∀ x : E, x ≠ 0 → ContinuousAt f x :=
      fun x hx => (hsmooth x hx).continuousAt
    have hf0 : HasFDerivAt f (0 : E →L[ℝ] F) 0 := posHom_hasFDerivAt_zero ha1 h0 hhom hcont_ne
    have hdiff : Differentiable ℝ f := fun x => by
      by_cases hx : x = 0
      · subst hx
        exact hf0.differentiableAt
      · exact (hsmooth x hx).differentiableAt (by simp)
    have hf'_0 : fderiv ℝ f 0 = 0 := hf0.fderiv
    have hf'_hom : ∀ t : ℝ, 0 < t → ∀ x : E,
        fderiv ℝ f (t • x) = t ^ (a - 1) • fderiv ℝ f x :=
      posHom_fderiv_hom hdiff hhom
    have hf'_smooth : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
      fun x hx => (hsmooth x hx).fderiv_right
        (by rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top)
    have hf'_cd : ContDiff ℝ (k : ℕ) (fderiv ℝ f) :=
      ih ha_sub hf'_0 hf'_hom hf'_smooth
    have hf'_cd' : ContDiff ℝ ((k : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) := by
      simpa only [WithTop.coe_natCast] using hf'_cd
    have hsucc : ContDiff ℝ (((k : ℕ∞) : WithTop ℕ∞) + 1) f :=
      contDiff_succ_iff_fderiv.mpr ⟨hdiff, fun h => absurd h WithTop.coe_ne_top, hf'_cd'⟩
    convert hsucc using 1
    rw [WithTop.coe_natCast, Nat.cast_succ]

theorem wake_smooth_integer (n : ℕ) (R c : ℝ) (hR : 0 < R) (b : Euclid3) :
    ContDiff ℝ ∞ (wakeProfile n R c b) := by
  have heq : wakeProfile (n : ℝ) R c b =
      fun x => (c / (1 + (‖x‖ ^ 2 / R ^ 2) ^ n)) • crossCLM b x := by
    funext x
    simp only [wakeProfile, crossCLM_apply]
    have hpow : (‖x‖ / R) ^ (2 * (n : ℝ)) = (‖x‖ ^ 2 / R ^ 2) ^ n := by
      rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul, div_pow]
    rw [hpow]
  rw [heq]
  have hden : ContDiff ℝ ∞ (fun x : Euclid3 => 1 + (‖x‖ ^ 2 / R ^ 2) ^ n) :=
    contDiff_const.add (((contDiff_norm_sq ℝ).div_const (R ^ 2)).pow n)
  have hden_ne : ∀ x : Euclid3, 1 + (‖x‖ ^ 2 / R ^ 2) ^ n ≠ 0 := fun x =>
    ne_of_gt (by positivity)
  exact (contDiff_const.div hden hden_ne).smul (crossCLM b).contDiff

theorem wake_regular {p R : ℝ} (hp : 5/2 < p) (hR : 0 < R) (c : ℝ) (b : Euclid3) :
    ContDiff ℝ (⌊2*p⌋₊ : ℕ) (wakeProfile p R c b) := by
  let m : ℕ := ⌊2 * p⌋₊
  have hm5 : 5 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm1 : 1 ≤ m := by omega
  have hm_le : (m : ℝ) ≤ 2 * p := Nat.floor_le (by linarith)
  have hm_sub_lt : ((m - 1 : ℕ) : ℝ) < 2 * p := by
    rw [Nat.cast_sub hm1]
    push_cast
    linarith
  have hm_lt_N : (m : ℝ) < 2 * p + 1 := by linarith
  have hm_sub_lt_4p2 : ((m - 1 : ℕ) : ℝ) < 4 * p - 2 := by linarith
  let D : Euclid3 → ℝ := fun x => R ^ (2 * p) + ‖x‖ ^ (2 * p)
  let N : Euclid3 → Euclid3 := fun x => ‖x‖ ^ (2 * p) • crossCLM b x
  let L_D : Euclid3 → (Euclid3 →L[ℝ] ℝ) := fun x => (2 * p * ‖x‖ ^ (2 * p - 2)) • innerSL ℝ x
  let M : Euclid3 → (Euclid3 →L[ℝ] Euclid3) :=
    fun x => (2 * p * ‖x‖ ^ (4 * p - 2)) • (innerSL ℝ x).smulRight (crossCLM b x)
  have hnorm2p_cd : ContDiff ℝ (m - 1 : ℕ) (fun x : Euclid3 => ‖x‖ ^ (2 * p)) := by
    refine contDiff_of_posHom (m - 1) hm_sub_lt ?_ ?_ ?_
    · rw [norm_zero, Real.zero_rpow (by linarith)]
    · intro t ht x
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_eq_mul,
        Real.mul_rpow ht.le (norm_nonneg x)]
    · intro x hx
      exact contDiffAt_norm_rpow (2 * p) x hx
  have hD_cd : ContDiff ℝ (m - 1 : ℕ) D := contDiff_const.add hnorm2p_cd
  have hD_pos : ∀ x : Euclid3, 0 < D x := fun x => by
    dsimp [D]
    positivity
  have hD_ne : ∀ x : Euclid3, D x ≠ 0 := fun x => (hD_pos x).ne'
  have hN_cd : ContDiff ℝ (m : ℕ) N := by
    refine contDiff_of_posHom m hm_lt_N ?_ ?_ ?_
    · simp [N]
    · intro t ht x
      simp only [N, norm_smul, Real.norm_eq_abs, abs_of_pos ht, map_smul,
        Real.mul_rpow ht.le (norm_nonneg x)]
      simp only [smul_smul]
      congr 1
      have htp : t ^ (2 * p) * t = t ^ (2 * p + 1) := by
        rw [Real.rpow_add ht, Real.rpow_one]
      rw [← htp]
      ring
    · intro x hx
      exact (contDiffAt_norm_rpow (2 * p) x hx).smul (crossCLM b).contDiff.contDiffAt
  have hN_fderiv_cd : ContDiff ℝ (m - 1 : ℕ) (fderiv ℝ N) :=
    hN_cd.fderiv_right (by norm_cast; omega)
  have hnorm4p2_cd : ContDiff ℝ (m - 1 : ℕ) (fun x : Euclid3 => ‖x‖ ^ (4 * p - 2)) := by
    refine contDiff_of_posHom (m - 1) hm_sub_lt_4p2 ?_ ?_ ?_
    · rw [norm_zero, Real.zero_rpow (by linarith)]
    · intro t ht x
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_eq_mul,
        Real.mul_rpow ht.le (norm_nonneg x)]
    · intro x hx
      exact contDiffAt_norm_rpow (4 * p - 2) x hx
  have hbilin : ContDiff ℝ ∞ (fun y : Euclid3 => (innerSL ℝ y).smulRight (crossCLM b y)) := by
    simpa only [innerSmulRightBilin_apply] using
      innerSmulRightBilin.contDiff.clm_apply (crossCLM b).contDiff
  have hM_cd : ContDiff ℝ (m - 1 : ℕ) M := by
    have hbilin' : ContDiff ℝ (m - 1 : ℕ)
        (fun y : Euclid3 => (innerSL ℝ y).smulRight (crossCLM b y)) :=
      hbilin.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
    exact (contDiff_const.mul hnorm4p2_cd).smul hbilin'
  have hrem_hasFDeriv : ∀ x : Euclid3,
      HasFDerivAt (fun y : Euclid3 => (D y)⁻¹ • N y)
        ((D x)⁻¹ • fderiv ℝ N x - (D x ^ 2)⁻¹ • M x) x := fun x => by
    have hD_at : HasFDerivAt D (L_D x) x :=
      (hasFDerivAt_norm_rpow_two_mul (by linarith) x).const_add (R ^ (2 * p))
    have hN_diff_at : DifferentiableAt ℝ N x :=
      ((hasFDerivAt_norm_rpow_two_mul (by linarith) x).differentiableAt).smul
        (crossCLM b).differentiableAt
    have hN_at : HasFDerivAt N (fderiv ℝ N x) x := hN_diff_at.hasFDerivAt
    have hD_inv_at : HasFDerivAt (fun y => (D y)⁻¹) ((-(D x ^ 2)⁻¹) • L_D x) x :=
      (hasDerivAt_inv (hD_ne x)).comp_hasFDerivAt x hD_at
    have hprod := hD_inv_at.smul hN_at
    have hM_eq : ((-(D x ^ 2)⁻¹) • L_D x).smulRight (N x) = -((D x ^ 2)⁻¹ • M x) := by
      ext v
      have hmul : ‖x‖ ^ (2 * p - 2) * ‖x‖ ^ (2 * p) = ‖x‖ ^ (4 * p - 2) := by
        by_cases hx : x = 0
        · subst hx
          rw [norm_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
            Real.zero_rpow (by linarith), mul_zero]
        · rw [← Real.rpow_add (norm_pos_iff.mpr hx)]
          congr 1
          ring
      simp only [L_D, N, M]
      rw [← hmul]
      simp [smul_smul, mul_assoc, mul_left_comm, mul_comm]
    convert hprod using 1
    rw [hM_eq]
    abel
  have hrem_diff : Differentiable ℝ (fun y : Euclid3 => (D y)⁻¹ • N y) :=
    fun x => (hrem_hasFDeriv x).differentiableAt
  have hrem_fderiv_eq : fderiv ℝ (fun y : Euclid3 => (D y)⁻¹ • N y) =
      fun x => (D x)⁻¹ • fderiv ℝ N x - (D x ^ 2)⁻¹ • M x :=
    funext fun x => (hrem_hasFDeriv x).fderiv
  have hD_inv_cd : ContDiff ℝ (m - 1 : ℕ) (fun x => (D x)⁻¹) := hD_cd.inv hD_ne
  have hD_sq_inv_cd : ContDiff ℝ (m - 1 : ℕ) (fun x => (D x ^ 2)⁻¹) :=
    (hD_cd.pow 2).inv (fun x => pow_ne_zero 2 (hD_ne x))
  have hrem_fderiv_cd : ContDiff ℝ (m - 1 : ℕ) (fderiv ℝ (fun y : Euclid3 => (D y)⁻¹ • N y)) := by
    rw [hrem_fderiv_eq]
    exact (hD_inv_cd.smul hN_fderiv_cd).sub (hD_sq_inv_cd.smul hM_cd)
  have hrem_fderiv_cd' : ContDiff ℝ (((m - 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fderiv ℝ (fun y : Euclid3 => (D y)⁻¹ • N y)) := by
    simpa only [WithTop.coe_natCast] using hrem_fderiv_cd
  have hrem_succ : ContDiff ℝ ((((m - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1)
      (fun y : Euclid3 => (D y)⁻¹ • N y) :=
    contDiff_succ_iff_fderiv.mpr ⟨hrem_diff, fun h => absurd h WithTop.coe_ne_top, hrem_fderiv_cd'⟩
  have hrem_cd : ContDiff ℝ (m : ℕ) (fun y : Euclid3 => (D y)⁻¹ • N y) := by
    convert hrem_succ using 1
    have hm_succ : (m - 1).succ = m := Nat.sub_add_cancel hm1
    rw [WithTop.coe_natCast, ← Nat.cast_succ, hm_succ]
  have heq : wakeProfile p R c b =
      fun x => c • crossCLM b x - c • ((D x)⁻¹ • N x) := by
    funext x
    simp only [wakeProfile, crossCLM_apply, D, N]
    rw [smul_smul, smul_smul, ← sub_smul]
    congr 1
    have hRp : 0 < R ^ (2 * p) := Real.rpow_pos_of_pos hR (2 * p)
    have hDpos : 0 < R ^ (2 * p) + ‖x‖ ^ (2 * p) := by positivity
    have h1pos : 0 < 1 + ‖x‖ ^ (2 * p) / R ^ (2 * p) := by positivity
    rw [Real.div_rpow (norm_nonneg x) hR.le (2 * p)]
    field_simp [hRp.ne', hDpos.ne', h1pos.ne']
    ring
  rw [heq]
  have hc : ContDiff ℝ (m : ℕ) (fun _ : Euclid3 => c) := contDiff_const
  exact (hc.smul (crossCLM b).contDiff).sub (hc.smul hrem_cd)

end Vortex
end
