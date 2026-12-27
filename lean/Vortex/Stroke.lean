-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Fields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Stroke

set_option autoImplicit false

section Algebra

variable {p K ρ I M Z : ℝ}

@[simp] theorem Dp_zero_impulse : Dp p K ρ 0 M = 0 := by
  simp [Dp]

@[simp] theorem Dp_zero_moment : Dp p K ρ I 0 = 0 := by
  simp [Dp]

theorem Dp_pos (hK : 0 < K) (hρ : 0 < ρ) (hI : I ≠ 0) (hM : 0 < M) :
    0 < Dp p K ρ I M := by
  rw [Dp, ite_eq_left (And.intro hI hM)]
  exact Real.rpow_pos_of_pos (div_pos (pow_pos (abs_pos.mpr hI) _) (by positivity)) _

theorem Dp_nonneg (hK : 0 < K) (hρ : 0 < ρ) : 0 ≤ Dp p K ρ I M := by
  by_cases h : I ≠ 0 ∧ 0 < M
  · exact (Dp_pos hK hρ h.1 h.2).le
  · simp only [Dp, ite_eq_right h, le_refl]

theorem Dp_of_moment_pos (hp : 5 / 2 < p) (hM : 0 < M) :
    Dp p K ρ I M =
      (|I| ^ 2 / (K * ρ ^ 2 * M ^ (5 / (2 * p)))) ^ (2 * p / (2 * p - 5)) := by
  by_cases hI : I = 0
  · have hr : 0 < 2 * p / (2 * p - 5) :=
      div_pos (by linarith only [hp]) (by linarith only [hp])
    simp [hI, Real.zero_rpow hr.ne']
  · rw [Dp, ite_eq_left (And.intro hI hM)]

/-- Exact rearrangement of the global wake inequality for positive moment.
Both the impulse and the enstrophy may vanish. -/
theorem global_wake_iff (hp : 5 / 2 < p) (hK : 0 < K) (hρ : 0 < ρ)
    (hM : 0 < M) (hZ : 0 ≤ Z) :
    |I| ^ 2 ≤ K * ρ ^ 2 * Z ^ ((2 * p - 5) / (2 * p)) * M ^ (5 / (2 * p)) ↔
      (|I| ^ 2 / (K * ρ ^ 2 * M ^ (5 / (2 * p)))) ^ (2 * p / (2 * p - 5)) ≤ Z := by
  have ha : 0 < (2 * p - 5) / (2 * p) :=
    div_pos (by linarith only [hp]) (by linarith only [hp])
  have hd : 0 < K * ρ ^ 2 * M ^ (5 / (2 * p)) := by positivity
  rw [← inv_div (2 * p - 5) (2 * p),
    Real.rpow_inv_le_iff_of_pos (div_nonneg (sq_nonneg |I|) hd.le) hZ ha,
    div_le_iff₀' hd, mul_right_comm (K * ρ ^ 2)]

/-- At zero moment the global wake inequality forces zero impulse. -/
theorem global_wake_zero_iff (hp : 5 / 2 < p) :
    |I| ^ 2 ≤ K * ρ ^ 2 * Z ^ ((2 * p - 5) / (2 * p)) * (0 : ℝ) ^ (5 / (2 * p)) ↔
      I = 0 := by
  have hb : 0 < 5 / (2 * p) := div_pos (by norm_num) (by linarith only [hp])
  rw [Real.zero_rpow hb.ne', mul_zero, sq_abs, sq_nonpos_iff]

/-- The zero-moment compatibility condition and the conditional floor together
are equivalent to the unrearranged inequality. -/
theorem global_wake_iff_Dp (hp : 5 / 2 < p) (hK : 0 < K) (hρ : 0 < ρ)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) :
    |I| ^ 2 ≤ K * ρ ^ 2 * Z ^ ((2 * p - 5) / (2 * p)) * M ^ (5 / (2 * p)) ↔
      (M = 0 → I = 0) ∧ Dp p K ρ I M ≤ Z := by
  rcases hM.eq_or_lt with h | h
  · subst M
    rw [global_wake_zero_iff hp, Dp_zero_moment]
    simp [hZ]
  · rw [global_wake_iff hp hK hρ h hZ, Dp_of_moment_pos hp h]
    simp [h.ne']

end Algebra

theorem measurable_Dp (p K ρ : ℝ) :
    Measurable (fun x : ℝ × ℝ => Dp p K ρ x.1 x.2) := by
  have hi : Measurable (fun x : ℝ × ℝ => x.1) := measurable_fst
  have hm : Measurable (fun x : ℝ × ℝ => x.2) := measurable_snd
  have hs : MeasurableSet {x : ℝ × ℝ | x.1 ≠ 0 ∧ 0 < x.2} :=
    (hi (measurableSet_singleton (0 : ℝ))).compl.inter
      (hm (measurableSet_Ioi (a := (0 : ℝ))))
  unfold Dp
  refine Measurable.ite hs ?_ measurable_const
  simp only [sq_abs]
  exact ((hi.pow_const (2 : ℕ)).div
    ((hm.pow_const (5 / (2 * p))).const_mul (K * ρ ^ 2))).pow_const
      (2 * p / (2 * p - 5))

/-- Domination by an integrable dissipation rate gives integrability of the
unscaled floor and the corresponding integral inequality. -/
theorem integrate_floor {ν : Measure ℝ} {c : ℝ} {D φ : ℝ → ℝ}
    (hc : 0 < c) (hφ : Integrable φ ν) (hD : AEMeasurable D ν)
    (hD0 : ∀ᵐ t ∂ν, 0 ≤ D t) (hle : ∀ᵐ t ∂ν, c * D t ≤ φ t) :
    Integrable D ν ∧ c * (∫ t, D t ∂ν) ≤ ∫ t, φ t ∂ν := by
  have hi : Integrable D ν := by
    refine (hφ.div_const c).mono' hD.aestronglyMeasurable ?_
    filter_upwards [hD0, hle] with t ht he
    rw [Real.norm_eq_abs, abs_of_nonneg ht]
    exact (le_div_iff₀' hc).mpr he
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae (hi.const_mul c) hφ hle

variable {τ μ ρ terminalLower Eterminal Wmech : ℝ} {φ : ℝ → ℝ}

section SupportFree

variable {p K : ℝ} {I M Z : ℝ → ℝ}
    (hp : 5 / 2 < p) (hK : 0 < K) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hφ : IntegrableOn φ (Set.Icc (0 : ℝ) τ))
    (hφ0 : ∀ᵐ t ∂timeMeasure τ, 0 ≤ φ t)
    (hφZ : ∀ᵐ t ∂timeMeasure τ, φ t = μ * Z t)
    (hI : AEMeasurable I (timeMeasure τ))
    (hM : AEMeasurable M (timeMeasure τ))
    (hM0 : ∀ᵐ t ∂timeMeasure τ, 0 ≤ M t)
    (hwake : ∀ᵐ t ∂timeMeasure τ,
      |I t| ^ 2 ≤ K * ρ ^ 2 * Z t ^ ((2 * p - 5) / (2 * p)) * M t ^ (5 / (2 * p)))

include hp hK hρ hμ hφ hφ0 hφZ hI hM hM0 hwake

/-- The support-free integrated floor follows from the global wake inequality
and the dissipation identity almost everywhere during the stroke. -/
theorem support_free_integral :
    IntegrableOn (fun t => Dp p K ρ (I t) (M t)) (Set.Icc (0 : ℝ) τ) ∧
    μ * (∫ t in Set.Icc (0 : ℝ) τ, Dp p K ρ (I t) (M t)) ≤
      ∫ t in Set.Icc (0 : ℝ) τ, φ t := by
  have hD : AEMeasurable (fun t => Dp p K ρ (I t) (M t)) (timeMeasure τ) :=
    (measurable_Dp p K ρ).comp_aemeasurable (hI.prodMk hM)
  refine integrate_floor hμ hφ.integrable hD (ae_of_all _ fun _ => Dp_nonneg hK hρ) ?_
  filter_upwards [hφ0, hφZ, hM0, hwake] with t ht he hm hw
  rw [he] at ht ⊢
  have hz : 0 ≤ Z t := (mul_nonneg_iff_of_pos_left hμ).mp ht
  exact mul_le_mul_of_nonneg_left
    ((global_wake_iff_Dp hp hK hρ hm hz).mp hw).2 hμ.le

/-- Support-free lower bounds for fluid input work and mechanical work. -/
theorem support_free_stroke (hE : terminalLower ≤ Eterminal)
    (hW : Eterminal + (∫ t in Set.Icc (0 : ℝ) τ, φ t) ≤ Wmech) :
    let lower := terminalLower + μ * (∫ t in Set.Icc (0 : ℝ) τ, Dp p K ρ (I t) (M t))
    lower ≤ Eterminal + (∫ t in Set.Icc (0 : ℝ) τ, φ t) ∧ lower ≤ Wmech := by
  have hd := (support_free_integral hp hK hρ hμ hφ hφ0 hφZ hI hM hM0 hwake).2
  have h := add_le_add hE hd
  exact ⟨h, h.trans hW⟩

end SupportFree

section Confined

variable {Q : ℝ → ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ)
    (hφ : IntegrableOn φ (Set.Icc (0 : ℝ) τ))
    (hQ : AEMeasurable Q (timeMeasure τ))
    (hQ0 : ∀ᵐ t ∂timeMeasure τ, 0 ≤ Q t)
    (hbound : ∀ᵐ t ∂timeMeasure τ, (4 * μ / ρ ^ 2) * Q t ≤ φ t)

include hρ hμ hφ hQ hQ0 hbound

/-- The confined quadratic cost may be instantiated with `form (J t) (I t)`.
Its nonnegativity and the pointwise bound also imply nonnegative dissipation. -/
theorem confined_integral :
    IntegrableOn Q (Set.Icc (0 : ℝ) τ) ∧
    (4 * μ / ρ ^ 2) * (∫ t in Set.Icc (0 : ℝ) τ, Q t) ≤
      ∫ t in Set.Icc (0 : ℝ) τ, φ t :=
  integrate_floor (c := 4 * μ / ρ ^ 2) (by positivity) hφ.integrable hQ hQ0 hbound

/-- Confined-vorticity lower bounds for fluid input work and mechanical work. -/
theorem confined_stroke (hE : terminalLower ≤ Eterminal)
    (hW : Eterminal + (∫ t in Set.Icc (0 : ℝ) τ, φ t) ≤ Wmech) :
    let lower := terminalLower + (4 * μ / ρ ^ 2) * (∫ t in Set.Icc (0 : ℝ) τ, Q t)
    lower ≤ Eterminal + (∫ t in Set.Icc (0 : ℝ) τ, φ t) ∧ lower ≤ Wmech := by
  have hd := (confined_integral hρ hμ hφ hQ hQ0 hbound).2
  have h := add_le_add hE hd
  exact ⟨h, h.trans hW⟩

end Confined

end Vortex.Stroke
end
