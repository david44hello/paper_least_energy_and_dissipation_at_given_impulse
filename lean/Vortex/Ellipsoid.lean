-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Axial
public import Vortex.BallGram

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Ellipsoid

set_option autoImplicit false

open CurlTests
open Axial.Ellipsoid (A k Jrigid Jpotential J)

def domain (a b c : ℝ) : Set X :=
  {x | x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 + x 2 ^ 2 / c ^ 2 < 1}

def axisLength (a b c : ℝ) : Axis → ℝ := ![a, b, c]

def stretch (a b c : ℝ) (x : X) : X :=
  WithLp.toLp 2 (fun i : Axis => axisLength a b c i * x i)

def normal (a b c : ℝ) (x : X) : X :=
  WithLp.toLp 2 ![x 0 / a ^ 2, x 1 / b ^ 2, x 2 / c ^ 2]

def DiagonalChange (a b c : ℝ) : Prop :=
  ∀ Q : QuadraticForm ℝ X, Continuous Q →
    (∫ x in domain a b c, Q x) =
      a * b * c * ∫ x in Metric.ball (0 : X) 1, Q (stretch a b c x)

def TangentGreen (Ω : Set X) (n : X → X) : Prop :=
  ∀ f : X → X, ContDiff ℝ 1 f → (∀ x, Swirl.div f x = 0) →
    (∀ x ∈ frontier Ω, ⟪f x, n x⟫_ℝ = 0) →
    ∀ w : Flow, ⇑w =ᵐ[volume] Ω.indicator f → w ∈ sol

abbrev coord (i : Axis) : X →L[ℝ] ℝ := EuclideanSpace.proj i

variable {D : Region} {a b c ρ μ I : ℝ}

theorem ball_coord_pair (i j : Axis) :
    (∫ x in Metric.ball (0 : X) 1, x i * x j) =
      if i = j then 4 * π / 15 else 0 := by
  have hc : Continuous (fun r : ℝ => r ^ 4 * (1 : ℝ)) := by fun_prop
  have hi : IntegrableOn (fun r : ℝ => r ^ 4 * (1 : ℝ)) (Set.Ioo 0 1) :=
    hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hv : (4 * π / 3) * (∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4) = 4 * π / 15 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_pow]
    norm_num
    ring
  simpa only [mul_one, hv] using
    Radial.setIntegral_ball_coord_mul_radial (f := fun _ => 1) measurable_const hi i j

theorem coord_pair (hd : D.set = domain a b c) (hcv : DiagonalChange a b c)
    (i j : Axis) :
    (∫ x in D.set, x i * x j) =
      if i = j then A a b c * axisLength a b c i ^ 2 else 0 := by
  let Q : QuadraticForm ℝ X :=
    QuadraticMap.linMulLin (coord i).toLinearMap (coord j).toLinearMap
  have hQ : Continuous Q := (coord i).continuous.mul (coord j).continuous
  have hp := hcv Q hQ
  change (∫ x in domain a b c, x i * x j) =
    a * b * c * (∫ x in Metric.ball (0 : X) 1,
      axisLength a b c i * x i * (axisLength a b c j * x j)) at hp
  have hm (x : X) :
      axisLength a b c i * x i * (axisLength a b c j * x j) =
        axisLength a b c i * axisLength a b c j * (x i * x j) :=
    mul_mul_mul_comm _ _ _ _
  rw [hd, hp]
  simp_rw [hm]
  rw [integral_const_mul, ball_coord_pair]
  by_cases hij : i = j
  · subst j
    simp [A]
    ring
  · simp [hij]

theorem transverse_moment (hd : D.set = domain a b c) (hcv : DiagonalChange a b c) :
    (∫ x in D.set, x 0 ^ 2 + x 1 ^ 2) = Jrigid a b c := by
  have hi (i : Axis) : IntegrableOn (fun x : X => x i * x i) D.set := by
    have hc : Continuous (fun x : X => x i * x i) :=
      (coord i).continuous.mul (coord i).continuous
    exact (hc.continuousOn.integrableOn_compact
      D.bounded.isCompact_closure).mono_set subset_closure
  simp only [sq]
  rw [integral_add (hi 0).integrable (hi 1).integrable,
    coord_pair hd hcv 0 0, coord_pair hd hcv 1 1]
  simp only [↓reduceIte]
  change A a b c * a ^ 2 + A a b c * b ^ 2 = _
  rw [Jrigid, mul_add]

def chi (a b : ℝ) (x : X) : ℝ := k a b * x 0 * x 1

theorem chi_smooth (a b : ℝ) : ContDiff ℝ ∞ (chi a b) := by
  have hp (i : Axis) : ContDiff ℝ ∞ (fun x : X => x i) := (coord i).contDiff
  have hk : ContDiff ℝ ∞ (fun _ : X => k a b) := contDiff_const
  exact (hk.mul (hp 0)).mul (hp 1)

theorem grad_chi (a b : ℝ) (x : X) :
    grad (chi a b) x = k a b • (x 1 • unitVec 0 + x 0 • unitVec 1) := by
  have hp (i : Axis) : HasFDerivAt (fun y : X => y i) (coord i) x :=
    (coord i).hasFDerivAt
  have dh := ((hp 0).const_mul (k a b)).fun_mul (hp 1)
  have he (i : Axis) :
      grad (chi a b) x i =
        k a b * x 0 * unitVec i 1 + x 1 * (k a b * unitVec i 0) := by
    change fderiv ℝ (fun y : X => k a b * y 0 * y 1) x (unitVec i) = _
    exact congrArg (fun L : X →L[ℝ] ℝ => L (unitVec i)) dh.fderiv
  apply ext3 <;> simp +decide [he, unit_coord, smul_eq_mul]
  ring

def axialField (a b : ℝ) : X →L[ℝ] X :=
  (-(1 + k a b)) • (coord 1).smulRight (unitVec 0) +
    (1 - k a b) • (coord 0).smulRight (unitVec 1)

theorem axialField_apply (a b : ℝ) (x : X) (i : Axis) :
    axialField a b x i =
      -(1 + k a b) * (x 1 * unitVec 0 i) +
        (1 - k a b) * (x 0 * unitVec 1 i) := rfl

theorem rotation_sub_field (a b : ℝ) (x : X) :
    rot 0 2 x - axialField a b x = grad (chi a b) x := by
  apply ext3 <;>
    simp +decide [rot, cross0, cross1, cross2, axialField_apply, grad_chi,
      unit_coord, smul_eq_mul] <;> ring

theorem div_axialField (a b : ℝ) (x : X) :
    Swirl.div (axialField a b) x = 0 := by
  unfold Swirl.div
  change (∑ i : Axis, fderiv ℝ (axialField a b) x (unitVec i) i) = 0
  rw [(axialField a b).hasFDerivAt.fderiv, Fin.sum_univ_three]
  simp +decide [axialField_apply, unit_coord]

theorem axialField_tangent (ha : 0 < a) (hb : 0 < b) (c : ℝ) (x : X) :
    ⟪axialField a b x, normal a b c x⟫_ℝ = 0 := by
  rw [Radial.inner_eq_sum_three]
  change axialField a b x 0 * (x 0 / a ^ 2) +
    axialField a b x 1 * (x 1 / b ^ 2) +
    axialField a b x 2 * (x 2 / c ^ 2) = 0
  have hs : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  simp +decide [axialField_apply, unit_coord, k]
  field_simp [hs]
  ring

theorem rigid_density (x : X) :
    ⟪rot 0 2 x, rot 0 2 x⟫_ℝ = x 0 ^ 2 + x 1 ^ 2 := by
  rw [Radial.inner_eq_sum_three]
  simp +decide [rot, cross0, cross1, cross2, unit_coord]
  ring

theorem potential_density (a b : ℝ) (x : X) :
    ⟪grad (chi a b) x, grad (chi a b) x⟫_ℝ =
      k a b ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [Radial.inner_eq_sum_three]
  simp +decide [grad_chi, unit_coord, smul_eq_mul]
  ring

variable (η : Cutoff D)

theorem rotation_rep (i : Axis) :
    ⇑(η.rotations 0 i) =ᵐ[volume] D.set.indicator (rot 0 i) :=
  η.mode_rep 0 (.inl i)

theorem projection_rep (ha : 0 < a) (hb : 0 < b)
    (hd : D.set = domain a b c)
    (hg : TangentGreen (domain a b c) (normal a b c)) :
    ⇑(D.inside.starProjection (η.rotations 0 2)) =ᵐ[volume]
      D.set.indicator (axialField a b) := by
  let w := D.truncated (axialField a b) (axialField a b).continuous
  have hw : ⇑w =ᵐ[volume] D.set.indicator (axialField a b) :=
    D.truncated_rep _ _
  have hm : w ∈ D.inside := by
    refine ⟨hg (axialField a b) (axialField a b).contDiff (div_axialField a b)
      (fun x _ => axialField_tangent ha hb c x) w ?_, D.core_confined _⟩
    rw [← hd]
    exact hw
  have hw' : agrees D.set w (axialField a b) := by
    filter_upwards [hw] with x hx h
    exact hx.trans (Set.indicator_of_mem h _)
  have ht : agrees D.set (η.rotations 0 2) (rot 0 2) := η.linear_agrees 0 2
  have he := Region.project_eq_of_grad D.gradients_inside ht hw'
    (chi_smooth a b) (rotation_sub_field a b)
  rw [he, Submodule.starProjection_eq_self_iff.mpr hm]
  exact hw

theorem zhukovskii (ha : 0 < a) (hb : 0 < b)
    (hd : D.set = domain a b c)
    (hg : TangentGreen (domain a b c) (normal a b c)) :
    ⇑(η.rotations 0 2 - D.inside.starProjection (η.rotations 0 2)) =ᵐ[volume]
      D.set.indicator (grad (chi a b)) := by
  filter_upwards [Lp.coeFn_sub (η.rotations 0 2)
    (D.inside.starProjection (η.rotations 0 2)), rotation_rep η 2,
    projection_rep η ha hb hd hg] with x hs ht hp
  rw [hs, Pi.sub_apply, ht, hp]
  by_cases hx : x ∈ D.set
  · simp only [Set.indicator_of_mem hx, rotation_sub_field]
  · simp [hx]

theorem rigid_sq (hd : D.set = domain a b c) (hcv : DiagonalChange a b c) :
    ‖η.rotations 0 2‖ ^ 2 = Jrigid a b c := by
  have ht := rotation_rep η 2
  rw [← real_inner_self_eq_norm_sq, Ball.cutoff_pair D.isOpen.measurableSet ht ht]
  simp_rw [rigid_density]
  exact transverse_moment hd hcv

theorem potential_sq_of_rep {v : Flow} (hd : D.set = domain a b c)
    (hcv : DiagonalChange a b c)
    (hv : ⇑v =ᵐ[volume] D.set.indicator (grad (chi a b))) :
    ‖v‖ ^ 2 = Jpotential a b c := by
  rw [← real_inner_self_eq_norm_sq, Ball.cutoff_pair D.isOpen.measurableSet hv hv]
  simp_rw [potential_density]
  rw [integral_const_mul, transverse_moment hd hcv, Jpotential]

theorem potential_sq (ha : 0 < a) (hb : 0 < b)
    (hd : D.set = domain a b c) (hcv : DiagonalChange a b c)
    (hg : TangentGreen (domain a b c) (normal a b c)) :
    ‖η.rotations 0 2 - D.inside.starProjection (η.rotations 0 2)‖ ^ 2 =
      Jpotential a b c :=
  potential_sq_of_rep hd hcv (zhukovskii η ha hb hd hg)

theorem projected_sq (ha : 0 < a) (hb : 0 < b)
    (hd : D.set = domain a b c) (hcv : DiagonalChange a b c)
    (hg : TangentGreen (domain a b c) (normal a b c)) :
    ‖D.inside.starProjection (η.rotations 0 2)‖ ^ 2 = J a b c := by
  rw [Axial.projection_sq, rigid_sq η hd hcv,
    potential_sq η ha hb hd hcv hg, Axial.Ellipsoid.J]

theorem inertia_zz (ha : 0 < a) (hb : 0 < b)
    (hd : D.set = domain a b c) (hcv : DiagonalChange a b c)
    (hg : TangentGreen (domain a b c) (normal a b c)) :
    η.inertia 0 2 2 =
      (4 * π * a * b * c / 15) * (4 * a ^ 2 * b ^ 2) / (a ^ 2 + b ^ 2) := by
  change ⟪D.inside.starProjection (η.rotations 0 2),
    D.inside.starProjection (η.rotations 0 2)⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, projected_sq η ha hb hd hcv hg]
  exact Axial.Ellipsoid.J_eq a b c

theorem minimum (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : D.set = domain a b c) (hcv : DiagonalChange a b c)
    (hg : TangentGreen (domain a b c) (normal a b c))
    (hρ : 0 < ρ) (hμ : 0 < μ) (I : ℝ) :
    Axial.Sharp D μ (Axial.impulse D ρ) I
      (4 * μ * I ^ 2 / (ρ ^ 2 * J a b c))
      ((2 * I / (ρ * J a b c)) • D.inside.starProjection (η.rotations 0 2)) :=
  Axial.Ellipsoid.minimum (D := D) (t := η.rotations 0 2)
    ha hb hc (η.linear_agrees 0 2) (rigid_sq η hd hcv)
    (potential_sq η ha hb hd hcv hg) hρ hμ I

theorem transverse_pair (ha : 0 < a) (hb : 0 < b)
    (hd : D.set = domain a b c) (hcv : DiagonalChange a b c)
    (hg : TangentGreen (domain a b c) (normal a b c))
    (i : Axis) (hi : i ≠ 2) :
    ⟪η.rotations 0 i, D.inside.starProjection (η.rotations 0 2)⟫_ℝ = 0 := by
  rw [Ball.cutoff_pair D.isOpen.measurableSet (rotation_rep η i)
    (projection_rep η ha hb hd hg)]
  have he (x : X) :
      ⟪rot 0 i x, axialField a b x⟫_ℝ =
        (if i = 0 then k a b - 1 else -(1 + k a b)) * (x 2 * x i) := by
    rw [Radial.inner_eq_sum_three]
    fin_cases i <;>
      simp +decide [rot, cross0, cross1, cross2, axialField_apply,
        unit_coord] at hi ⊢ <;> ring
  simp_rw [he]
  rw [integral_const_mul, coord_pair hd hcv 2 i, ite_eq_right (Ne.symm hi), mul_zero]

theorem aligned_minimum (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : D.set = domain a b c) (hcv : DiagonalChange a b c)
    (hg : TangentGreen (domain a b c) (normal a b c))
    (hρ : 0 < ρ) (hμ : 0 < μ) (I : ℝ) :
    let d := 2 * I / (ρ * J a b c)
    let w₀ := d • D.inside.starProjection (η.rotations 0 2)
    let vort := D.set.indicator (fun x => d • axialField a b x)
    let P := Region.linearImpulse ρ (η.rotations 0)
    let B := 4 * μ * I ^ 2 / (ρ ^ 2 * J a b c)
    w₀ ∈ D.inside ∧ P w₀ = ![0, 0, I] ∧
    ⇑w₀ =ᵐ[volume] vort ∧ dissipation μ w₀ = B ∧
    ∀ w ∈ D.inside, P w = ![0, 0, I] →
      B ≤ dissipation μ w ∧
      (dissipation μ w = B ↔ ⇑w =ᵐ[volume] vort) := by
  let d := 2 * I / (ρ * J a b c)
  let v := D.inside.starProjection (η.rotations 0 2)
  let P := Region.linearImpulse ρ (η.rotations 0)
  have hm := minimum η ha hb hc hd hcv hg hρ hμ I
  have hv : ⇑v =ᵐ[volume] D.set.indicator (axialField a b) :=
    projection_rep η ha hb hd hg
  have hrep : ⇑(d • v) =ᵐ[volume]
      D.set.indicator (fun x => d • axialField a b x) := by
    filter_upwards [Lp.coeFn_smul d v, hv] with x hs hx
    rw [hs, Pi.smul_apply, hx]
    by_cases h : x ∈ D.set <;> simp [h]
  have hp (w : Flow) (hw : w ∈ D.inside) :
      Axial.impulse D ρ w = P w 2 :=
    Axial.impulse_eq_linearImpulse (f := η.rotations 0) (η.linear_agrees 0 2) hw ρ
  refine ⟨hm.mem, ?_, hrep, hm.cost, ?_⟩
  · have hz (i : Axis) (hi : i ≠ 2) : P (d • v) i = 0 := by
      have ho : ⟪η.rotations 0 i, v⟫_ℝ = 0 :=
        transverse_pair η ha hb hd hcv hg i hi
      change ρ / 2 * (1 * ⟪η.rotations 0 i, d • v⟫_ℝ) = 0
      rw [real_inner_smul_right, ho]
      ring
    funext i
    fin_cases i
    · exact hz 0 (by decide)
    · exact hz 1 (by decide)
    · exact (hp (d • v) hm.mem).symm.trans hm.target
  · intro w hw hI
    have h₂ : P w 2 = I := congrFun hI 2
    obtain ⟨hle, heq⟩ := hm.optimal w hw ((hp w hw).trans h₂)
    refine ⟨hle, heq.trans ⟨?_, fun h => Lp.ext (h.trans hrep.symm)⟩⟩
    rintro rfl
    exact hrep

theorem comparison (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : D.set = domain a b c) (hcv : DiagonalChange a b c)
    (hg : TangentGreen (domain a b c) (normal a b c))
    (hρ : 0 < ρ) (hμ : 0 < μ) (hI : I ≠ 0) :
    let R := ‖η.rotations 0 2‖ ^ 2
    let S := η.inertia 0 2 2
    let G := (a ^ 2 + b ^ 2) ^ 2 / (4 * a ^ 2 * b ^ 2)
    (4 * μ * I ^ 2 / (ρ ^ 2 * S)) /
      (4 * μ * I ^ 2 / (ρ ^ 2 * R)) = G ∧
    R / S = G ∧ 1 ≤ G := by
  have hs : η.inertia 0 2 2 = J a b c := by
    change ⟪D.inside.starProjection (η.rotations 0 2),
      D.inside.starProjection (η.rotations 0 2)⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq, projected_sq η ha hb hd hcv hg]
  dsimp only
  rw [rigid_sq η hd hcv, hs]
  exact ⟨Axial.Ellipsoid.bound_ratio ha hb hc hρ hμ hI,
    Axial.Ellipsoid.inertia_ratio ha hb hc, Axial.Ellipsoid.gain_ge_one ha hb⟩

end Vortex.Ellipsoid
end
