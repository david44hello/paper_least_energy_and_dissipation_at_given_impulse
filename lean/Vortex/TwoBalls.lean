-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Symmetry
public import Vortex.BallGram

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Metric
open scoped InnerProductSpace

namespace Vortex

variable {R : ℝ}

namespace Cutoff

variable {D : Region} (η : Cutoff D) {c : Fin 2 → X}

/-- Remark 1. The effective inertia, its inverse and its inverse quadratic
form for two equal balls with disjoint closures. -/
theorem two_balls (hu : D.set = ⋃ i, ball (c i) R)
    (hd : Pairwise fun i j => Disjoint (closure (ball (c i) R)) (closure (ball (c j) R)))
    (hg : ∀ i, Region.BallGreen (c i) R) (o : X) :
    η.inertia o = (16 * π * R ^ 5 / 15) • (1 : Matrix Axis Axis ℝ) ∧
    (η.inertia o)⁻¹ = (15 / (16 * π * R ^ 5)) • (1 : Matrix Axis Axis ℝ) ∧
    ∀ I : X, form (η.inertia o) I.ofLp = 15 * ‖I‖ ^ 2 / (16 * π * R ^ 5) := by
  have hr : 0 < R := by
    obtain ⟨x, hx⟩ := D.nonempty
    rw [hu, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    exact lt_of_le_of_lt dist_nonneg (mem_ball.mp hi)
  let E (i : Fin 2) : Region := ⟨ball (c i) R, isOpen_ball,
    ⟨c i, mem_ball_self hr⟩, isBounded_ball⟩
  let ζ (i : Fin 2) : Cutoff (E i) := (E i).has_cutoff.some
  have hi (i : Fin 2) :
      (ζ i).inertia o = (8 * π * R ^ 5 / 15) • (1 : Matrix Axis Axis ℝ) := by
    have hs := (ζ i).inertia_shift (c i) (o - c i)
    rw [show c i + (o - c i) = o by abel] at hs
    exact hs.trans ((ζ i).ball_inertia rfl hr (hg i))
  have hJ : η.inertia o = (16 * π * R ^ 5 / 15) • (1 : Matrix Axis Axis ℝ) := by
    rw [η.additivity E ζ hu hd o, Fin.sum_univ_two, hi, hi, ← add_smul]
    congr 1
    ring
  have hK : (η.inertia o)⁻¹ = (15 / (16 * π * R ^ 5)) • (1 : Matrix Axis Axis ℝ) := by
    have hp : 0 < 16 * π * R ^ 5 / 15 := by positivity
    rw [hJ, ← inv_div (16 * π * R ^ 5) 15]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  exact ⟨hJ, hK, fun I => by
    rw [form, hK, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, Swirl.dotProduct_self_eq_norm_sq]
    ring⟩

/-- Moving either center and changing the origin leave both tensors unchanged. -/
theorem two_balls_independent {D' : Region} (ζ : Cutoff D') {c' : Fin 2 → X}
    (hu : D.set = ⋃ i, ball (c i) R)
    (hd : Pairwise fun i j => Disjoint (closure (ball (c i) R)) (closure (ball (c j) R)))
    (hg : ∀ i, Region.BallGreen (c i) R)
    (hu' : D'.set = ⋃ i, ball (c' i) R)
    (hd' : Pairwise fun i j => Disjoint (closure (ball (c' i) R)) (closure (ball (c' j) R)))
    (hg' : ∀ i, Region.BallGreen (c' i) R) (o o' : X) :
    η.inertia o = ζ.inertia o' ∧ (η.inertia o)⁻¹ = (ζ.inertia o')⁻¹ := by
  have h := (η.two_balls hu hd hg o).1.trans (ζ.two_balls hu' hd' hg' o').1.symm
  exact ⟨h, by rw [h]⟩

end Cutoff

private theorem ball_integrable {c : X} {f : X → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict (ball c R)) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
    ball_subset_closedBall

/-- The bilinear parallel axis theorem for a ball centered at `c`,
with rotations taken about `o`. -/
theorem Ball.parallel_axis (c o a b : X) (hr : 0 < R) :
    (∫ x in ball c R, ⟪cross a (x-o), cross b (x-o)⟫_ℝ) =
      8 * π * R ^ 5 / 15 * ⟪a,b⟫_ℝ +
      4 * π * R ^ 3 / 3 * (⟪a,b⟫_ℝ * ‖c-o‖ ^ 2 - ⟪a,c-o⟫_ℝ * ⟪b,c-o⟫_ℝ) := by
  let f (y : X) := ⟪cross a y, cross b (c-o)⟫_ℝ + ⟪cross a (c-o), cross b y⟫_ℝ
  have hz : (∫ x in ball c R, f (x-c)) = 0 := by
    apply Ball.parity c R f
    intro y
    simp only [f, ← CurlTests.crossB_apply, map_neg, inner_neg_left, inner_neg_right]
    ring
  have he (x : X) :
      ⟪cross a (x-o), cross b (x-o)⟫_ℝ =
        ⟪cross a (x-c), cross b (x-c)⟫_ℝ + f (x-c) +
          ⟪cross a (c-o), cross b (c-o)⟫_ℝ := by
    rw [show x - o = x - c + (c - o) by abel]
    simp only [f, ← CurlTests.crossB_apply, map_add, inner_add_left, inner_add_right]
    ring
  have hv : volume.real (ball c R) = 4 * π * R ^ 3 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hc : ⟪cross a (c-o), cross b (c-o)⟫_ℝ =
      ⟪a,b⟫_ℝ * ‖c-o‖ ^ 2 - ⟪a,c-o⟫_ℝ * ⟪b,c-o⟫_ℝ :=
    Radial.inner_V_V a b (c-o)
  rw [funext he, integral_add, integral_add, hz, add_zero, Ball.rotation_pair c a b hr,
    setIntegral_const, smul_eq_mul, hv, hc]
  all_goals
    apply ball_integrable
    simp only [f, ← CurlTests.crossB_apply]
    fun_prop

namespace Cutoff

variable {D : Region} (η : Cutoff D) {o a : X}

theorem rigid_mulVec_apply (o v : X) (i : Axis) :
    (gram ℝ (η.rotations o) *ᵥ v.ofLp) i =
      ∫ x in D.set, ⟪cross (unitVec i) (x-o), cross v (x-o)⟫_ℝ := by
  have h := congrFun (moments_synth 1 (η.rotations o) v.ofLp) i
  simp only [moments, tensor, one_smul, one_mul] at h
  exact h.symm.trans (Ball.cutoff_pair D.isOpen.measurableSet
    (η.mode_rep o (.inl i)) (η.synth_rot_rep o v.ofLp))

/-- Rigid inertia about the midpoint, acting on an arbitrary vector. -/
theorem two_balls_rigid (hu : D.set = ball (o+a) R ∪ ball (o-a) R)
    (hd : Disjoint (ball (o+a) R) (ball (o-a) R)) (v : X) :
    gram ℝ (η.rotations o) *ᵥ v.ofLp =
      (16 * π * R ^ 5 / 15 + 8 * π * R ^ 3 / 3 * ‖a‖ ^ 2) • v.ofLp -
        (8 * π * R ^ 3 / 3 * ⟪v,a⟫_ℝ) • a.ofLp := by
  have hr : 0 < R := by
    obtain ⟨x, hx⟩ := D.nonempty
    rw [hu] at hx
    rcases hx with hx | hx <;> exact lt_of_le_of_lt dist_nonneg (mem_ball.mp hx)
  funext i
  have hi (c : X) : IntegrableOn
      (fun x => ⟪cross (unitVec i) (x-o), cross v (x-o)⟫_ℝ) (ball c R) := by
    apply ball_integrable
    simp only [← CurlTests.crossB_apply]
    fun_prop
  have he (x : X) : ⟪unitVec i,x⟫_ℝ = x i := by
    rw [real_inner_comm, unit_inner]
  rw [η.rigid_mulVec_apply o v i, hu,
    setIntegral_union hd measurableSet_ball (hi (o+a)) (hi (o-a)),
    Ball.parallel_axis (o+a) o (unitVec i) v hr,
    Ball.parallel_axis (o-a) o (unitVec i) v hr,
    show o + a - o = a by abel, show o - a - o = -a by abel,
    norm_neg, inner_neg_right, inner_neg_right]
  simp only [he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem two_balls_rigid_form (hu : D.set = ball (o+a) R ∪ ball (o-a) R)
    (hd : Disjoint (ball (o+a) R) (ball (o-a) R)) (v : X) :
    v.ofLp ⬝ᵥ (gram ℝ (η.rotations o) *ᵥ v.ofLp) =
      16 * π * R ^ 5 / 15 * ‖v‖ ^ 2 +
      8 * π * R ^ 3 / 3 * (‖v‖ ^ 2 * ‖a‖ ^ 2 - ⟪v,a⟫_ℝ ^ 2) := by
  rw [η.two_balls_rigid hu hd v, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Swirl.dotProduct_self_eq_norm_sq,
    ← Swirl.inner_eq_dotProduct v a]
  ring

/-- The axial eigenvalue is constant. The transverse eigenvalue grows
quadratically in the distance between the centers. -/
theorem two_balls_rigid_eigenvalues (hu : D.set = ball (o+a) R ∪ ball (o-a) R)
    (hd : Disjoint (ball (o+a) R) (ball (o-a) R)) :
    gram ℝ (η.rotations o) *ᵥ a.ofLp = (16 * π * R ^ 5 / 15) • a.ofLp ∧
    ∀ v : X, ⟪v,a⟫_ℝ = 0 →
      gram ℝ (η.rotations o) *ᵥ v.ofLp =
        (16 * π * R ^ 5 / 15 + 2 * π * R ^ 3 / 3 * dist (o+a) (o-a) ^ 2) • v.ofLp := by
  constructor
  · rw [η.two_balls_rigid hu hd a, real_inner_self_eq_norm_sq, add_smul]
    abel
  · intro v hv
    have hs : o + a - (o - a) = (2 : ℝ) • a := by
      rw [two_smul]
      abel
    rw [η.two_balls_rigid hu hd v, hv, mul_zero, zero_smul, sub_zero,
      dist_eq_norm, hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring

end Cutoff

end Vortex
end
