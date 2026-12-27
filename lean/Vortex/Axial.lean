-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Modes

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Axial

set_option autoImplicit false

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {v w : H} {ρ μ J I : ℝ}

theorem deficit (μ : ℝ) (hρ : 0 < ρ) (hv : ‖v‖ ^ 2 = J) (hJ : 0 < J)
    (hi : ρ / 2 * ⟪v, w⟫_ℝ = I) :
    μ * ‖w‖ ^ 2 - 4 * μ * I ^ 2 / (ρ ^ 2 * J) =
      μ * ‖w - (2 * I / (ρ * J)) • v‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v w,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, ← hi]
  field_simp
  ring

theorem sharp (hρ : 0 < ρ) (hμ : 0 < μ) (hv : ‖v‖ ^ 2 = J) (hJ : 0 < J)
    (hi : ρ / 2 * ⟪v, w⟫_ℝ = I) :
    4 * μ * I ^ 2 / (ρ ^ 2 * J) ≤ μ * ‖w‖ ^ 2 ∧
    (μ * ‖w‖ ^ 2 = 4 * μ * I ^ 2 / (ρ ^ 2 * J) ↔
      w = (2 * I / (ρ * J)) • v) := by
  have h := deficit μ hρ hv hJ hi
  constructor
  · rw [← sub_nonneg, h]
    exact mul_nonneg hμ.le (sq_nonneg _)
  · rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hμ.ne',
      sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

theorem attain (hρ : 0 < ρ) (hμ : 0 < μ) (hv : ‖v‖ ^ 2 = J) (hJ : 0 < J)
    (I : ℝ) :
    let w₀ := (2 * I / (ρ * J)) • v
    ρ / 2 * ⟪v, w₀⟫_ℝ = I ∧
    μ * ‖w₀‖ ^ 2 = 4 * μ * I ^ 2 / (ρ ^ 2 * J) := by
  have hi : ρ / 2 * ⟪v, (2 * I / (ρ * J)) • v⟫_ℝ = I := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    field_simp
  exact ⟨hi, (sharp hρ hμ hv hJ hi).2.mpr rfl⟩

end Inner

structure Sharp (D : Region) (μ : ℝ) (P : Flow → ℝ) (I B : ℝ) (w₀ : Flow) : Prop where
  mem : w₀ ∈ D.inside
  target : P w₀ = I
  cost : dissipation μ w₀ = B
  optimal : ∀ w ∈ D.inside, P w = I →
    B ≤ dissipation μ w ∧ (dissipation μ w = B ↔ w = w₀)

section Vorticity

variable {D : Region} {ρ μ J I : ℝ} {t v w : Flow}

theorem Sharp.velocity {P : Flow → ℝ} {B : ℝ} {w₀ : Flow}
    (h : Sharp D μ P I B w₀) (hb : D.Inversion) :
    (∃! u : Flow, HasVorticity u w₀) ∧
    (∃! u : Flow, ∃ w ∈ D.inside,
      P w = I ∧ HasVorticity u w ∧ dissipation μ w = B) := by
  refine ⟨hb _ h.mem, ?_⟩
  obtain ⟨u, hu, hu_unique⟩ := hb _ h.mem
  refine ⟨u, ⟨w₀, h.mem, h.target, hu, h.cost⟩, ?_⟩
  rintro u' ⟨w, hw, hp, hu', he⟩
  rw [(h.optimal w hw hp).2.mp he] at hu'
  exact hu_unique u' hu'

theorem single_mode {P : Flow → ℝ} (hv : v ∈ D.inside)
    (hn : ‖v‖ ^ 2 = J) (hJ : 0 < J) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hP : ∀ w ∈ D.inside, P w = ρ / 2 * ⟪v, w⟫_ℝ) (I : ℝ) :
    Sharp D μ P I (4 * μ * I ^ 2 / (ρ ^ 2 * J))
      ((2 * I / (ρ * J)) • v) := by
  have hm := D.inside.smul_mem (2 * I / (ρ * J)) hv
  obtain ⟨hp, hc⟩ := attain hρ hμ hn hJ I
  refine ⟨hm, (hP _ hm).trans hp, hc, ?_⟩
  intro w hw hi
  exact sharp hρ hμ hn hJ ((hP w hw).symm.trans hi)

def impulse (D : Region) (ρ : ℝ) (w : Flow) : ℝ :=
  ρ / 2 * ∫ x in D.set, ⟪rot 0 2 x, w x⟫_ℝ

theorem impulse_eq_raw (ht : agrees D.set t (rot 0 2))
    (hw : w ∈ D.inside) (ρ : ℝ) :
    impulse D ρ w = ρ / 2 * ⟪t, w⟫_ℝ := by
  have hconf : w ∈ confined D.set := hw
  have hz : agrees D.setᶜ w 0 := hconf.2
  unfold impulse
  rw [MeasureTheory.L2.inner_def, ← integral_indicator D.isOpen.measurableSet]
  apply congrArg (ρ / 2 * ·)
  apply integral_congr_ae
  filter_upwards [ht, hz] with x hx hy
  by_cases he : x ∈ D.set
  · rw [Set.indicator_of_mem he, hx he]
  · rw [Set.indicator_of_notMem he, show w x = 0 from hy he, inner_zero_right]

theorem impulse_eq_linearImpulse {f : Axis → Flow}
    (hf : agrees D.set (f 2) (rot 0 2)) (hw : w ∈ D.inside) (ρ : ℝ) :
    impulse D ρ w = Region.linearImpulse ρ f w 2 := by
  rw [impulse_eq_raw hf hw]
  change _ = ρ / 2 * (1 * ⟪f 2, w⟫_ℝ)
  rw [one_mul]

theorem projection_inner (t : Flow) (hw : w ∈ D.inside) :
    ⟪D.inside.starProjection t, w⟫_ℝ = ⟪t, w⟫_ℝ := by
  have h := D.inside.starProjection_inner_eq_zero t w hw
  rw [inner_sub_left] at h
  exact (sub_eq_zero.mp h).symm

theorem projection_sq (D : Region) (t : Flow) :
    ‖D.inside.starProjection t‖ ^ 2 =
      ‖t‖ ^ 2 - ‖t - D.inside.starProjection t‖ ^ 2 := by
  have h := projection_inner (D := D) t (D.inside.starProjection_apply_mem t)
  rw [norm_sub_sq_real, ← h, real_inner_self_eq_norm_sq]
  ring

open CurlTests Rigid in
theorem projection_pos (hd : D.LocalExact) (ht : agrees D.set t (rot 0 2)) :
    0 < ‖D.inside.starProjection t‖ ^ 2 := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hz
  have ho := D.inside.sub_starProjection_mem_orthogonal t
  rw [hz, sub_zero] at ho
  have hs : ContDiff ℝ 1 (rot 0 2) := by
    change ContDiff ℝ 1 (fun x : X => crossB (unitVec 2) (x - 0))
    fun_prop
  obtain ⟨x, hx⟩ := D.nonempty
  have he := hd t _ ht hs ho x hx
  change curl (fun y : X => cross (unitVec 2) (y - 0)) x = 0 at he
  rw [curl_linear] at he
  have hu := (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp he
  simp [unitVec, EuclideanSpace.single] at hu

theorem projected (ht : agrees D.set t (rot 0 2))
    (hv : v = D.inside.starProjection t)
    (hn : ‖v‖ ^ 2 = J) (hJ : 0 < J) (hρ : 0 < ρ) (hμ : 0 < μ) (I : ℝ) :
    Sharp D μ (impulse D ρ) I (4 * μ * I ^ 2 / (ρ ^ 2 * J))
      ((2 * I / (ρ * J)) • v) := by
  subst v
  refine single_mode (D := D) (P := impulse D ρ)
    (D.inside.starProjection_apply_mem t) hn hJ hρ hμ ?_ I
  intro w hw
  rw [impulse_eq_raw ht hw, projection_inner t hw]

theorem viscous (ht : agrees D.set t (rot 0 2))
    (hv : v = D.inside.starProjection t)
    (hn : ‖v‖ ^ 2 = J) (hJ : 0 < J) (hb : D.Inversion)
    (hρ : 0 < ρ) (hμ : 0 < μ) (I : ℝ) :
    let w₀ := (2 * I / (ρ * J)) • v
    let B := 4 * μ * I ^ 2 / (ρ ^ 2 * J)
    w₀ ∈ D.inside ∧ ρ / 2 * ⟪t, w₀⟫_ℝ = I ∧ impulse D ρ w₀ = I ∧
    (∃! u : Flow, HasVorticity u w₀) ∧ dissipation μ w₀ = B ∧
    ∀ w ∈ D.inside, ρ / 2 * ⟪t, w⟫_ℝ = I →
      B ≤ dissipation μ w ∧ (dissipation μ w = B ↔ w = w₀) := by
  have h := projected ht hv hn hJ hρ hμ I
  refine ⟨h.mem, (impulse_eq_raw ht h.mem ρ).symm.trans h.target,
    h.target, hb _ h.mem, h.cost, ?_⟩
  intro w hw hi
  exact h.optimal w hw ((impulse_eq_raw ht hw ρ).trans hi)

end Vorticity

namespace Ellipsoid

def A (a b c : ℝ) : ℝ := 4 * π * a * b * c / 15

def k (a b : ℝ) : ℝ := (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)

def Jrigid (a b c : ℝ) : ℝ := A a b c * (a ^ 2 + b ^ 2)

def Jpotential (a b c : ℝ) : ℝ := k a b ^ 2 * Jrigid a b c

def J (a b c : ℝ) : ℝ := Jrigid a b c - Jpotential a b c

def gain (a b : ℝ) : ℝ := (a ^ 2 + b ^ 2) ^ 2 / (4 * a ^ 2 * b ^ 2)

variable {a b c ρ μ I : ℝ}

theorem J_eq (a b c : ℝ) :
    J a b c = A a b c * (4 * a ^ 2 * b ^ 2) / (a ^ 2 + b ^ 2) := by
  by_cases hs : a ^ 2 + b ^ 2 = 0
  · simp [J, Jpotential, Jrigid, k, hs]
  unfold J Jpotential Jrigid k
  field_simp [hs]
  ring

theorem A_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < A a b c := by
  unfold A
  positivity

theorem Jrigid_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < Jrigid a b c := by
  unfold Jrigid
  exact mul_pos (A_pos ha hb hc) (by positivity)

theorem J_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < J a b c := by
  rw [J_eq]
  have hA := A_pos ha hb hc
  positivity

theorem inertia_ratio (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Jrigid a b c / J a b c = gain a b := by
  have hA := A_pos ha hb hc
  rw [J_eq, Jrigid, gain, div_div_eq_mul_div, mul_assoc,
    mul_div_mul_left _ _ hA.ne', sq (a ^ 2 + b ^ 2)]

theorem gain_ge_one (ha : 0 < a) (hb : 0 < b) :
    1 ≤ gain a b := by
  unfold gain
  rw [one_le_div₀ (by positivity)]
  nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)]

theorem bound_eq_gain_mul (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ρ μ I : ℝ) :
    4 * μ * I ^ 2 / (ρ ^ 2 * J a b c) =
      gain a b * (4 * μ * I ^ 2 / (ρ ^ 2 * Jrigid a b c)) := by
  rw [← inertia_ratio ha hb hc,
    div_mul_eq_div_div _ _ (J a b c),
    div_mul_eq_div_div _ _ (Jrigid a b c),
    div_mul_div_cancel₀' (Jrigid_pos ha hb hc).ne']

theorem naive_le (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hμ : 0 < μ) (ρ I : ℝ) :
    4 * μ * I ^ 2 / (ρ ^ 2 * Jrigid a b c) ≤
      4 * μ * I ^ 2 / (ρ ^ 2 * J a b c) := by
  have hr := Jrigid_pos ha hb hc
  rw [bound_eq_gain_mul ha hb hc]
  exact le_mul_of_one_le_left (by positivity) (gain_ge_one ha hb)

theorem bound_ratio (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hρ : 0 < ρ) (hμ : 0 < μ) (hI : I ≠ 0) :
    (4 * μ * I ^ 2 / (ρ ^ 2 * J a b c)) /
      (4 * μ * I ^ 2 / (ρ ^ 2 * Jrigid a b c)) = gain a b := by
  have hr := Jrigid_pos ha hb hc
  have hn : 4 * μ * I ^ 2 / (ρ ^ 2 * Jrigid a b c) ≠ 0 := by positivity
  rw [bound_eq_gain_mul ha hb hc, mul_div_cancel_right₀ _ hn]

theorem minimum {D : Region} {t : Flow}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : agrees D.set t (rot 0 2))
    (hr : ‖t‖ ^ 2 = Jrigid a b c)
    (hp : ‖t - D.inside.starProjection t‖ ^ 2 = Jpotential a b c)
    (hρ : 0 < ρ) (hμ : 0 < μ) (I : ℝ) :
    Sharp D μ (impulse D ρ) I (4 * μ * I ^ 2 / (ρ ^ 2 * J a b c))
      ((2 * I / (ρ * J a b c)) • D.inside.starProjection t) := by
  have hn : ‖D.inside.starProjection t‖ ^ 2 = J a b c := by
    unfold J
    rw [projection_sq, hr, hp]
  exact projected ht rfl hn (J_pos ha hb hc) hρ hμ I

end Ellipsoid

namespace Torus

def J (R r : ℝ) : ℝ :=
  2 * π ^ 2 * R ^ 3 * r ^ 2 * (1 + 3 * r ^ 2 / (4 * R ^ 2))

variable {R r ρ μ : ℝ}

theorem J_pos (hR : 0 < R) (hr : 0 < r) : 0 < J R r := by
  unfold J
  positivity

theorem bound_eq (R r ρ μ I : ℝ) :
    4 * μ * I ^ 2 / (ρ ^ 2 * J R r) =
      2 * μ * I ^ 2 /
        (π ^ 2 * ρ ^ 2 * R ^ 3 * r ^ 2 * (1 + 3 * r ^ 2 / (4 * R ^ 2))) := by
  have hd : ρ ^ 2 * J R r =
      2 * (π ^ 2 * ρ ^ 2 * R ^ 3 * r ^ 2 * (1 + 3 * r ^ 2 / (4 * R ^ 2))) := by
    unfold J
    ring
  rw [hd, show 4 * μ * I ^ 2 = 2 * (2 * μ * I ^ 2) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem minimum {D : Region} {t v : Flow}
    (hR : 0 < R) (hr : 0 < r)
    (ht : agrees D.set t (rot 0 2))
    (hv : v = D.inside.starProjection t) (hn : ‖v‖ ^ 2 = J R r)
    (hρ : 0 < ρ) (hμ : 0 < μ) (I : ℝ) :
    Sharp D μ (impulse D ρ) I
      (2 * μ * I ^ 2 /
        (π ^ 2 * ρ ^ 2 * R ^ 3 * r ^ 2 * (1 + 3 * r ^ 2 / (4 * R ^ 2))))
      ((2 * I / (ρ * J R r)) • v) := by
  rw [← bound_eq]
  exact projected ht hv hn (J_pos hR hr) hρ hμ I

theorem confined_minimum {D : Region} {t : Flow}
    (hR : 0 < R) (hr : 0 < r)
    (ht : agrees D.set t (rot 0 2)) (hm : t ∈ D.inside)
    (hn : ‖t‖ ^ 2 = J R r) (hρ : 0 < ρ) (hμ : 0 < μ) (I : ℝ) :
    Sharp D μ (impulse D ρ) I
      (2 * μ * I ^ 2 /
        (π ^ 2 * ρ ^ 2 * R ^ 3 * r ^ 2 * (1 + 3 * r ^ 2 / (4 * R ^ 2))))
      ((2 * I / (ρ * J R r)) • t) := by
  rw [← bound_eq]
  exact single_mode (D := D) (P := impulse D ρ) hm hn (J_pos hR hr) hρ hμ
    (fun _ hw => impulse_eq_raw ht hw ρ) I

end Torus

end Vortex.Axial
end
