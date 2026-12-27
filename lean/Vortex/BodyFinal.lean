-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.BodyBound
public import Vortex.MassStrict
public import Vortex.BallFinal

@[expose] public section
noncomputable section
open MeasureTheory Real Matrix Metric

namespace Vortex.RigidBody

private theorem invert {M : Matrix Axis Axis ℝ} (hM : M.PosDef) (v : Axis → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ v) = v := by
  let := hM.isUnit.invertible
  rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

theorem strict_form {M : Matrix Axis Axis ℝ} {c : ℝ} (hM : M.PosDef)
    (hc : 0 < c) (hA : (M - c • (1 : Matrix Axis Axis ℝ)).PosDef)
    {I : Axis → ℝ} (hne : I ≠ 0) :
    form M I < form (M - c • (1 : Matrix Axis Axis ℝ)) I := by
  let A := M - c • (1 : Matrix Axis Axis ℝ)
  let x := M⁻¹ *ᵥ I
  let y := A⁻¹ *ᵥ I
  have hx : M *ᵥ x = I := invert hM I
  have hy : A *ᵥ y = I := invert hA I
  have hn : x ≠ 0 := by
    intro h
    exact hne (hx.symm.trans (by rw [h, Matrix.mulVec_zero]))
  have hp : 0 < x ⬝ᵥ x := by
    have h1 : (1 : Matrix Axis Axis ℝ).PosDef := PosDef.one
    simpa only [star_trivial,one_mulVec] using h1.dotProduct_mulVec_pos hn
  have hq : 0 ≤ (y-x) ⬝ᵥ (A *ᵥ (y-x)) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (y-x)
  have hs : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
    simpa only [star_trivial] using hA.isHermitian.star_dotProduct_mulVec_comm y x
  have hax : A *ᵥ x = I - c • x := by
    unfold A
    rw [Matrix.sub_mulVec, hx, Matrix.smul_mulVec, one_mulVec]
  rw [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hs,hy,hax,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at hq
  change I ⬝ᵥ x < I ⬝ᵥ y
  rw [dotProduct_comm I x,dotProduct_comm I y]
  linarith [mul_pos hc hp]

variable {D : Region} {B : Set X} {ρ R : ℝ} {o : X} {u : Flow} (η : Cutoff D)

/-- Terminal rest gives the corrected bound. A positive body volume strictly
raises the floor for every nonzero impulse. -/
theorem positive_body (hex : D.NoPeriods) (hρ : 0 < ρ)
    (hu : u ∈ admissible D.set) (hB : MeasurableSet B) (hBD : B ⊆ D.set)
    (hrest : agrees B u 0) (o : X) :
    let M := tensor ρ (fun i : Axis => D.kirchhoff (η.tests o) (.inl i))
    let I := η.impulse o ρ u ∘ Sum.inl
    let A := M - (ρ * volume.real B) • (1 : Matrix Axis Axis ℝ)
    A.PosDef ∧ form A I / 2 ≤ fluidEnergy ρ B u ∧
      (0 < volume.real B → I ≠ 0 → form M I / 2 < form A I / 2) := by
  have hp := η.translation_mass_strict o hρ hBD
  refine ⟨hp,body_bound η o hex hρ hu hB hBD hrest hp,fun hvol hn => ?_⟩
  have hM := (η.positive o hρ).submatrix (Sum.inl_injective (β := Axis))
  exact div_lt_div_of_pos_right (strict_form hM (mul_pos hρ hvol) hp hn) (by norm_num)

theorem ball_body (he : D.set = ball o R) (hr : 0 < R)
    (hg : Region.BallGreen o R) (hd : MeasureCurl.CompactDensity)
    (hs : MeasureCurl.ScalarDensity) (hex : D.NoPeriods) (hρ : 0 < ρ)
    (hu : u ∈ admissible D.set) (hB : MeasurableSet B) (hBD : B ⊆ D.set)
    (hrest : agrees B u 0) :
    let I := η.impulse o ρ u ∘ Sum.inl
    let m := 2*π*ρ*R^3 - ρ * volume.real B
    0 < m ∧ (I ⬝ᵥ I) / (2*m) ≤ fluidEnergy ρ B u ∧
      (B = ball o (R/2) → (I ⬝ᵥ I) / (2*m) = (12/11) * ((I ⬝ᵥ I)/(4*π*ρ*R^3))) := by
  intro I m
  obtain ⟨hp,h,_⟩ := positive_body η hex hρ hu hB hBD hrest o
  have ht : tensor ρ (fun i : Axis => D.kirchhoff (η.tests o) (.inl i)) =
      (2*π*ρ*R^3) • (1 : Matrix Axis Axis ℝ) := by
    change (η.virtual o ρ).submatrix Sum.inl Sum.inl = _
    rw [η.sphere_mass he hd hs hr hg ρ]
    rfl
  rw [ht,← sub_smul] at hp h
  have hm : 0 < m := by
    simpa [m] using hp.diag_pos (i := 0)
  refine ⟨hm,?_,?_⟩
  · rw [form,Cutoff.scalar_solve _ hm, dotProduct_smul,smul_eq_mul] at h
    convert h using 1
    change (I ⬝ᵥ I) / (2*m) = (m⁻¹ * (I ⬝ᵥ I)) / 2
    rw [mul_comm (2:ℝ) m, div_mul_eq_div_div, div_eq_inv_mul _ m]
  · intro hball
    have hv : volume.real B = 4*π*(R/2)^3/3 := by
      rw [hball,Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      ring
    have hme : m = (11/6)*π*ρ*R^3 := by unfold m; rw [hv]; ring
    rw [hme]
    field_simp
    ring

end Vortex.RigidBody
end
