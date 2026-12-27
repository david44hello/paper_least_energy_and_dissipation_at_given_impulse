-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Vortex.Circulation
public import Vortex.Shift
public import Vortex.Neumann

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.GlobalShift

set_option autoImplicit false

open CurlTests Covariance

private theorem grad_smooth {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (grad φ) := by
  have hd := (contDiff_infty_iff_fderiv.mp hφ).2
  apply (contDiff_piLp 2).2
  intro i
  change ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (unitVec i))
  exact hd.clm_apply contDiff_const

private theorem grad_compact {φ : X → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (grad φ) := by
  refine hc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  by_contra h
  apply hx
  apply PiLp.ext
  intro i
  simp [grad, fderiv_of_notMem_tsupport ℝ h]

private theorem grad_coord_deriv {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x v : X) (i : Axis) :
    fderiv ℝ (grad φ) x v i = fderiv ℝ (fderiv ℝ φ) x v (unitVec i) := by
  let P : X →L[ℝ] ℝ := EuclideanSpace.proj i
  let A := ContinuousLinearMap.apply ℝ ℝ (unitVec i)
  have hd := (contDiff_infty_iff_fderiv.mp hφ).2
  have h₁ := P.hasFDerivAt.comp x
    ((grad_smooth hφ).differentiable (by simp) x).hasFDerivAt
  have h₂ := A.hasFDerivAt.comp x (hd.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun L : X →L[ℝ] ℝ => L v) (h₁.unique h₂)

theorem curl_grad {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : X) :
    curl (grad φ) x = 0 := by
  have hs : IsSymmSndFDerivAt ℝ φ x := by
    apply hφ.contDiffAt.isSymmSndFDerivAt
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have h (i j : Axis) :
      fderiv ℝ (grad φ) x (unitVec i) j =
        fderiv ℝ (grad φ) x (unitVec j) i := by
    rw [grad_coord_deriv hφ, grad_coord_deriv hφ]
    exact hs _ _
  rw [curl, Fin.sum_univ_three]
  apply ext3 <;>
    simp +decide [cross0, cross1, cross2, unit_coord, h 0 1, h 0 2, h 1 2]

private theorem curl_sub {f g : X → X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    curl (f - g) x = curl f x - curl g x := by
  unfold curl
  rw [fderiv_sub hf hg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => map_sub (crossB (unitVec i)) _ _

private theorem curl_row_sub {v : X → X} {f : Six → X → X}
    (hv : ContDiff ℝ ∞ v) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (q : Six → ℝ) (x : X) :
    curl (v - ∑ j, q j • f j) x =
      curl v x - synth (fun j => curl (f j) x) q := by
  have hd : HasFDerivAt (∑ j, q j • f j)
      (∑ j, q j • fderiv ℝ (f j) x) x := by
    apply HasFDerivAt.sum
    intro j _
    exact ((hf j).differentiable (by simp) x).hasFDerivAt.const_smul (q j)
  rw [curl_sub (hv.differentiable (by simp) x) hd.differentiableAt]
  apply congrArg (fun z : X => curl v x - z)
  unfold synth curl
  rw [hd.fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, ← crossB_apply,
    map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

variable {D : Region}

/-- Subtracting the gradient of the cutoff scalar gives an exterior
test potential with the same curl. -/
theorem curl_cutoff_grad_mem_exteriorTests (η : Cutoff D)
    {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (g : Flow)
    (hg : (g : X → X) =ᵐ[volume] curl (fun x => η.value x • grad χ x)) :
    g ∈ exteriorTests D.set := by
  let f : X → X := η.value • grad χ
  let p := η.value * χ
  have hf : ContDiff ℝ ∞ f := η.smooth.smul (grad_smooth hχ)
  have hfc : HasCompactSupport f := η.compact.smul_right
  have hp : ContDiff ℝ ∞ p := η.smooth.mul hχ
  have hpc : HasCompactSupport p := η.compact.mul_right
  have hd := grad_smooth hp
  apply Submodule.subset_span
  refine ⟨f - grad p, hf.sub hd, hfc.sub (grad_compact hpc), ?_, ?_⟩
  · intro x ht hx
    have he : p =ᶠ[𝓝 x] χ := by
      filter_upwards [η.near x hx] with y hy
      simp [p, hy]
    have hder : fderiv ℝ p =ᶠ[𝓝 x] fderiv ℝ χ := he.fderiv
    have hz : f - grad p =ᶠ[𝓝 x] 0 := by
      filter_upwards [η.near x hx, hder] with y hy hdy
      change η.value y • grad χ y - grad p y = 0
      rw [hy, one_smul, grad, grad, hdy, sub_self]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) ht
  · filter_upwards [hg] with x hx
    rw [curl_sub (hf.differentiable (by simp) x)
      (hd.differentiable (by simp) x), curl_grad hp, sub_zero]
    exact hx

private def modeScale : Six → ℝ :=
  Sum.elim (fun _ => 1 / 2) (fun _ => 1 / 3)

private def modePrimitive (o a : X) : Six → X → ℝ :=
  Sum.elim (fun i y => ⟪-cross (unitVec i) a, y⟫_ℝ)
    (fun i y => shiftPotential a (unitVec i) (y - o))

private theorem primitive_smooth (o a : X) (i : Six) :
    ContDiff ℝ ∞ (modePrimitive o a i) := by
  rcases i with i | i
  · change ContDiff ℝ ∞ (fun y : X => ⟪-cross (unitVec i) a, y⟫_ℝ)
    exact contDiff_const.inner ℝ contDiff_id
  · exact (shift_smooth a (unitVec i)).comp (contDiff_id.sub contDiff_const)

private theorem mode_shift (o a x : X) (i : Six) :
    modes (o + a) i x -
      synth (fun j => modes o j x) (shear a.ofLp (3 / 2) i) =
        grad (modePrimitive o a i) x := by
  rcases i with i | i
  · have hs : shear a.ofLp (3 / 2) (.inl i) = Pi.single (.inl i) 1 := by
      funext j
      rcases j with j | j <;>
        simp [shear, Matrix.one_apply, Pi.single_apply, eq_comm]
    simpa [modePrimitive, hs, synth, Pi.single_apply, ite_smul, modes]
      using shift_rot o a x i
  · exact shift_mode_right o a x i

private theorem grad_scale (c : ℝ) (φ : X → ℝ) (x : X) :
    grad (c • φ) x = c • grad φ x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (c • φ) x (unitVec i) = c • fderiv ℝ φ x (unitVec i)
  rw [fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply]

private theorem potential_mode (η : X → ℝ) (o : X) (i : Six) (x : X) :
    vectorPotential η o i x = (η x * modeScale i) • modes o i x := by
  rcases i with i | i <;>
    simp [vectorPotential, modeScale, modes, rot, div_eq_mul_inv]

/-- The normalizations of the two potentials convert the mode shear
with coefficient three halves into the impulse shear. -/
private theorem shear_scale (a : X) (i j : Six) :
    shear a.ofLp 1 i j * modeScale j =
      modeScale i * shear a.ofLp (3 / 2) i j := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp [modeScale, shear, Matrix.smul_apply, smul_eq_mul] <;> ring

private theorem potential_shift (η : X → ℝ) (o a : X) (i : Six) :
    vectorPotential η (o + a) i -
        (∑ j, shear a.ofLp 1 i j • vectorPotential η o j) =
      fun x => η x • grad (modeScale i • modePrimitive o a i) x := by
  funext x
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, potential_mode]
  rw [grad_scale, ← mode_shift, smul_smul (η x) (modeScale i), smul_sub]
  apply congrArg (fun z : X => (η x * modeScale i) • modes (o + a) i x - z)
  simp only [synth, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (shear a.ofLp 1 i j) (η x), shear_scale,
    mul_assoc (η x) (modeScale i)]

theorem test_shift_mem (η : Cutoff D) (o a : X) (i : Six) :
    η.tests (o + a) i - synth (η.tests o) (shear a.ofLp 1 i) ∈
      exteriorTests D.set := by
  let q := shear a.ofLp 1 i
  have hχ : ContDiff ℝ ∞ (modeScale i • modePrimitive o a i) :=
    (primitive_smooth o a i).const_smul (modeScale i)
  refine curl_cutoff_grad_mem_exteriorTests η hχ _ ?_
  rw [← potential_shift η.value o a i]
  have ht (j : Six) :
      agrees Set.univ (η.tests o j) (curl (vectorPotential η.value o j)) := by
    filter_upwards [η.test_rep o j] with x hx _
    exact hx
  filter_upwards [Lp.coeFn_sub (η.tests (o + a) i) (synth (η.tests o) q),
    η.test_rep (o + a) i, synth_agrees ht q] with x hsub hx hs
  rw [hsub, Pi.sub_apply, hx, hs (Set.mem_univ x)]
  exact (curl_row_sub (potential_smooth η.smooth (o + a) i)
    (potential_smooth η.smooth o) q x).symm

/-- Origin covariance of impulse on the full admissible space,
including fields with nonzero exterior periods. -/
theorem impulse_shift (η : Cutoff D) (o a : X) (ρ : ℝ)
    {u : Flow} (hu : u ∈ admissible D.set) :
    η.impulse (o + a) ρ u =
      Covariance.shear a.ofLp 1 *ᵥ η.impulse o ρ u := by
  rw [Cutoff.impulse_eq, Cutoff.impulse_eq]
  funext i
  change ρ * ⟪η.tests (o + a) i, u⟫_ℝ =
    shear a.ofLp 1 i ⬝ᵥ moments ρ (η.tests o) u
  rw [duality]
  have h := Submodule.inner_right_of_mem_orthogonal (test_shift_mem η o a i) hu.2
  rw [inner_sub_left, sub_eq_zero] at h
  exact congrArg (ρ * ·) h

alias impulse_shift_admissible := impulse_shift

/-- The columnwise law holds for any family of admissible fields. -/
theorem coupling_shift_admissible {κ : Type*} (η : Cutoff D)
    {e : κ → Flow} (he : ∀ k, e k ∈ admissible D.set) (o a : X) (ρ : ℝ) :
    (Matrix.of fun i j => η.impulse (o + a) ρ (e j) i) =
      Covariance.shear a.ofLp 1 * (Matrix.of fun i j => η.impulse o ρ (e j) i) := by
  ext i j
  simpa only [Matrix.of_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct] using
    congrFun (impulse_shift η o a ρ (he j)) i

/-- Origin covariance of the harmonic coupling matrix. -/
theorem coupling_shift {κ : Type*} (η : Cutoff D)
    {e : κ → Flow} (he : ∀ k, e k ∈ D.harmonic) (o a : X) (ρ : ℝ) :
    (Matrix.of fun i j => η.impulse (o + a) ρ (e j) i) =
      Covariance.shear a.ofLp 1 * (Matrix.of fun i j => η.impulse o ρ (e j) i) :=
  coupling_shift_admissible η (e := e) (fun k => (he k).1) o a ρ

theorem coupling_tests_shift {κ : Type*} (η : Cutoff D)
    {e : κ → Flow} (he : ∀ k, e k ∈ admissible D.set) (o a : X) (ρ : ℝ) :
    Region.coupling ρ (η.tests (o + a)) e =
      Covariance.shear a.ofLp 1 * Region.coupling ρ (η.tests o) e := by
  simpa only [Region.coupling, Cutoff.impulse_eq] using
    coupling_shift_admissible η he o a ρ

end Vortex.GlobalShift
end
