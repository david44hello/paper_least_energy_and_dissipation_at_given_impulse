-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Axial
public import Vortex.BallGram

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.TorusGeometry

set_option autoImplicit false

open CurlTests

def perpRadius (x : X) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

def torus (R r : ℝ) : Set X :=
  {x : X | (perpRadius x - R) ^ 2 + x 2 ^ 2 < r ^ 2}

def normal (R : ℝ) (x : X) : X :=
  WithLp.toLp 2 ![x 0 * (1 - R / perpRadius x), x 1 * (1 - R / perpRadius x), x 2]

/-- Toroidal change of variables after integration in the azimuthal angle. -/
def ToroidalChange (R r : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f →
    (∫ x in torus R r, f (perpRadius x)) =
      ∫ s in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..(2 * π),
        2 * π * s * (R + s * cos θ) * f (R + s * cos θ)

/-- Classical Green identity for divergence-free fields tangent to the torus. -/
def TorusGreen (R r : ℝ) : Prop :=
  ∀ f : X → X, ContDiff ℝ 1 f → (∀ x, Swirl.div f x = 0) →
    (∀ x : X, (perpRadius x - R) ^ 2 + x 2 ^ 2 = r ^ 2 →
      ⟪f x, normal R x⟫_ℝ = 0) →
    ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x in torus R r, ⟪grad φ x, f x⟫_ℝ) = 0

theorem perpRadius_sq (x : X) :
    perpRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))

variable {R r ρ μ : ℝ}

theorem perpRadius_pos (hr : 0 < r) (hR : r < R) {x : X}
    (hx : (perpRadius x - R) ^ 2 + x 2 ^ 2 ≤ r ^ 2) :
    0 < perpRadius x := by
  have h : (R - perpRadius x) ^ 2 ≤ r ^ 2 := by
    nlinarith only [hx, sq_nonneg (x 2)]
  linarith only [le_of_sq_le_sq h hr.le, hR]

theorem normal_sq (hr : 0 < r) (hR : r < R) {x : X}
    (hx : (perpRadius x - R) ^ 2 + x 2 ^ 2 = r ^ 2) :
    ‖normal R x‖ ^ 2 = r ^ 2 := by
  have hp := perpRadius_pos hr hR hx.le
  have hm : perpRadius x * (1 - R / perpRadius x) = perpRadius x - R := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
  rw [Radial.norm_sq_eq_sum_three]
  change (x 0 * (1 - R / perpRadius x)) ^ 2 +
    (x 1 * (1 - R / perpRadius x)) ^ 2 + x 2 ^ 2 = r ^ 2
  rw [mul_pow, mul_pow, ← add_mul, ← perpRadius_sq x, ← mul_pow, hm, hx]

theorem rotation_apply (x : X) :
    rot 0 2 x = WithLp.toLp 2 ![-x 1, x 0, 0] := by
  apply ext3
  · change rot 0 2 x 0 = -x 1
    simp +decide [rot, cross0, unit_coord]
  · change rot 0 2 x 1 = x 0
    simp +decide [rot, cross1, unit_coord]
  · change rot 0 2 x 2 = 0
    simp +decide [rot, cross2, unit_coord]

theorem rotation_sq (x : X) :
    ⟪rot 0 2 x, rot 0 2 x⟫_ℝ = perpRadius x ^ 2 := by
  rw [Radial.inner_eq_sum_three, rotation_apply, perpRadius_sq]
  change (-x 1) * (-x 1) + x 0 * x 0 + (0 : ℝ) * 0 = x 0 ^ 2 + x 1 ^ 2
  ring

theorem rotation_tangent (R : ℝ) (x : X) :
    ⟪rot 0 2 x, normal R x⟫_ℝ = 0 := by
  rw [Radial.inner_eq_sum_three, rotation_apply]
  change (-x 1) * (x 0 * (1 - R / perpRadius x)) +
    x 0 * (x 1 * (1 - R / perpRadius x)) + 0 * x 2 = 0
  ring

theorem rotation_smooth : ContDiff ℝ 1 (rot 0 2) := by
  change ContDiff ℝ 1 (fun x : X => crossB (unitVec 2) (x - 0))
  fun_prop

theorem rotation_div (x : X) : Swirl.div (rot 0 2) x = 0 := by
  change (∑ j : Axis, fderiv ℝ (fun y : X => cross (unitVec 2) (y - 0))
    x (unitVec j) j) = 0
  rw [(linear_deriv (unitVec 2) 0 x).fderiv, Fin.sum_univ_three]
  simp +decide [crossB_apply, cross0, cross1, cross2, unit_coord]

theorem circle_cos :
    (∫ θ in (0 : ℝ)..(2 * π), cos θ) = 0 := by
  rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]

theorem circle_cos_sq :
    (∫ θ in (0 : ℝ)..(2 * π), cos θ ^ 2) = π := by
  rw [integral_cos_sq, Real.sin_two_pi, Real.sin_zero]
  ring

theorem circle_cos_cube :
    (∫ θ in (0 : ℝ)..(2 * π), cos θ ^ 3) = 0 := by
  rw [integral_cos_pow_three, Real.sin_two_pi, Real.sin_zero]
  ring

theorem circle_cube (R s : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), (R + s * cos θ) ^ 3) =
      2 * π * R ^ 3 + 3 * π * R * s ^ 2 := by
  have he (θ : ℝ) :
      (R + s * cos θ) ^ 3 =
        R ^ 3 + 3 * R ^ 2 * s * cos θ +
          3 * R * s ^ 2 * cos θ ^ 2 + s ^ 3 * cos θ ^ 3 := by
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, circle_cos, circle_cos_sq, circle_cos_cube]
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

theorem angular_integral (R s : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π),
      2 * π * s * (R + s * cos θ) * (R + s * cos θ) ^ 2) =
      4 * π ^ 2 * R ^ 3 * s + 6 * π ^ 2 * R * s ^ 3 := by
  have he (u : ℝ) :
      2 * π * s * u * u ^ 2 = 2 * π * s * u ^ 3 := by
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, circle_cube]
  ring

theorem radial_integral (hR : 0 < R) (r : ℝ) :
    (∫ s in (0 : ℝ)..r, 4 * π ^ 2 * R ^ 3 * s + 6 * π ^ 2 * R * s ^ 3) =
      Axial.Torus.J R r := by
  rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num [Axial.Torus.J]
    field_simp
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

theorem integral_perpRadius_sq (hR : 0 < R) (hc : ToroidalChange R r) :
    (∫ x in torus R r, perpRadius x ^ 2) = Axial.Torus.J R r := by
  rw [hc (fun t => t ^ 2) (by fun_prop)]
  simp_rw [angular_integral]
  exact radial_integral hR r

variable {D : Region}

theorem sol_of_integral {w : Flow} {f : X → X}
    (hw : ⇑w =ᵐ[volume] D.set.indicator f)
    (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x in D.set, ⟪grad φ x, f x⟫_ℝ) = 0) :
    w ∈ sol := by
  have ho : gradients ≤ (Submodule.span ℝ {w})ᗮ := by
    unfold gradients
    apply Submodule.span_le.mpr
    rintro g ⟨φ, hφ, hc, hg⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [L2.inner_def, ← h φ hφ hc, ← integral_indicator D.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hg, hw] with x hx hy
    by_cases he : x ∈ D.set <;> simp [hx, hy, he]
  exact (Submodule.mem_orthogonal gradients w).mpr fun g hg =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (ho hg)

variable (η : Cutoff D)

theorem rotation_rep :
    ⇑(η.rotations 0 2) =ᵐ[volume] D.set.indicator (rot 0 2) :=
  η.mode_rep 0 (.inl 2)

theorem rotation_mem (hd : D.set = torus R r) (hg : TorusGreen R r) :
    η.rotations 0 2 ∈ D.inside := by
  refine ⟨?_, η.mode_supported 0 (.inl 2)⟩
  apply sol_of_integral (D := D) (rotation_rep η)
  rw [hd]
  exact hg (rot 0 2) rotation_smooth rotation_div
    (fun x _ => rotation_tangent R x)

theorem rotation_norm_sq (hd : D.set = torus R r)
    (hR : 0 < R) (hc : ToroidalChange R r) :
    ‖η.rotations 0 2‖ ^ 2 = Axial.Torus.J R r := by
  rw [← real_inner_self_eq_norm_sq,
    Ball.cutoff_pair D.isOpen.measurableSet (rotation_rep η) (rotation_rep η), hd]
  simp_rw [rotation_sq]
  exact integral_perpRadius_sq hR hc

theorem inertia_zz (hd : D.set = torus R r) (hr : 0 < r) (hR : r < R)
    (hc : ToroidalChange R r) (hg : TorusGreen R r) :
    η.inertia 0 2 2 =
      2 * π ^ 2 * R ^ 3 * r ^ 2 * (1 + 3 * r ^ 2 / (4 * R ^ 2)) := by
  change ⟪D.inside.starProjection (η.rotations 0 2),
    D.inside.starProjection (η.rotations 0 2)⟫_ℝ = _
  rw [Submodule.starProjection_eq_self_iff.mpr (rotation_mem η hd hg),
    real_inner_self_eq_norm_sq]
  exact rotation_norm_sq η hd (hr.trans hR) hc

theorem minimum (hd : D.set = torus R r) (hr : 0 < r) (hR : r < R)
    (hc : ToroidalChange R r) (hg : TorusGreen R r)
    (hρ : 0 < ρ) (hμ : 0 < μ) (I : ℝ) :
    Axial.Sharp D μ (Axial.impulse D ρ) I
      (2 * μ * I ^ 2 /
        (π ^ 2 * ρ ^ 2 * R ^ 3 * r ^ 2 * (1 + 3 * r ^ 2 / (4 * R ^ 2))))
      ((2 * I / (ρ * Axial.Torus.J R r)) • η.rotations 0 2) :=
  Axial.Torus.confined_minimum (hr.trans hR) hr
    (η.linear_agrees 0 2) (rotation_mem η hd hg)
    (rotation_norm_sq η hd (hr.trans hR) hc) hρ hμ I

theorem velocity (hd : D.set = torus R r) (hr : 0 < r) (hR : r < R)
    (hc : ToroidalChange R r) (hg : TorusGreen R r) (hb : D.Inversion)
    (hρ : 0 < ρ) (hμ : 0 < μ) (I : ℝ) :
    (∃! u : Flow, HasVorticity u
      ((2 * I / (ρ * Axial.Torus.J R r)) • η.rotations 0 2)) ∧
    (∃! u : Flow, ∃ w ∈ D.inside,
      Axial.impulse D ρ w = I ∧ HasVorticity u w ∧
      dissipation μ w = 2 * μ * I ^ 2 /
        (π ^ 2 * ρ ^ 2 * R ^ 3 * r ^ 2 * (1 + 3 * r ^ 2 / (4 * R ^ 2)))) :=
  Axial.Sharp.velocity (minimum η hd hr hR hc hg hρ hμ I) hb

end Vortex.TorusGeometry
end
