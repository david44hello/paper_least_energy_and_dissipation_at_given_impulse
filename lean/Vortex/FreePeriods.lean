-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Periods

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.FreePeriods

set_option autoImplicit false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

def effectiveMass (ρ : ℝ) (M : Matrix ι ι ℝ) (C : Matrix ι κ ℝ)
    (L : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  M + (1 / ρ) • (C * L⁻¹ * Cᵀ)

variable {ρ : ℝ} {M : Matrix ι ι ℝ} {L : Matrix κ κ ℝ}

omit [Fintype ι] in
theorem effectiveMass_pos (hρ : 0 < ρ) (hM : M.PosDef) (hL : L.PosDef)
    (C : Matrix ι κ ℝ) : (effectiveMass ρ M C L).PosDef := by
  have hC : (C * L⁻¹ * Cᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hL.inv.posSemidef.mul_mul_conjTranspose_same C
  exact hM.add_posSemidef (hC.smul (div_nonneg zero_le_one hρ.le))

private theorem quad_nonneg (hM : M.PosDef) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg x

private theorem quad_sub (hM : M.PosDef) (x y : ι → ℝ) :
    (x - y) ⬝ᵥ (M *ᵥ (x - y)) =
      x ⬝ᵥ (M *ᵥ x) - 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
  have hs : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    simpa only [star_trivial] using hM.isHermitian.star_dotProduct_mulVec_comm y x
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs]
  ring

variable [DecidableEq ι]

def optimalPeriods (ρ : ℝ) (M : Matrix ι ι ℝ) (C : Matrix ι κ ℝ)
    (L : Matrix κ κ ℝ) (p : ι → ℝ) : κ → ℝ :=
  (1 / ρ) • (L⁻¹ *ᵥ (Cᵀ *ᵥ ((effectiveMass ρ M C L)⁻¹ *ᵥ p)))

private theorem mul_inv_action (hM : M.PosDef) (x : ι → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ x) = x := by
  let := hM.isUnit.invertible
  rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

theorem optimal_equations (hρ : 0 < ρ) (hM : M.PosDef) (hL : L.PosDef)
    (C : Matrix ι κ ℝ) (p : ι → ℝ) :
    let q := (effectiveMass ρ M C L)⁻¹ *ᵥ p
    let a₀ := optimalPeriods ρ M C L p
    p - C *ᵥ a₀ = M *ᵥ q ∧ ρ • (L *ᵥ a₀) = Cᵀ *ᵥ q := by
  intro q a₀
  have ha : a₀ = (1 / ρ) • (L⁻¹ *ᵥ (Cᵀ *ᵥ q)) := rfl
  constructor
  · have hp : effectiveMass ρ M C L *ᵥ q = p :=
      mul_inv_action (effectiveMass_pos hρ hM hL C) p
    apply sub_eq_iff_eq_add.mpr
    refine hp.symm.trans ?_
    rw [effectiveMass, Matrix.add_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul]
  · rw [ha, Matrix.mulVec_smul, mul_inv_action hL, smul_smul, one_div,
      mul_inv_cancel₀ hρ.ne', one_smul]

theorem cost_split (hρ : 0 < ρ) (hM : M.PosDef) (hL : L.PosDef)
    (C : Matrix ι κ ℝ) (p : ι → ℝ) (a : κ → ℝ) :
    let a₀ := optimalPeriods ρ M C L p
    let b := a - a₀
    form M (p - C *ᵥ a) + ρ * (a ⬝ᵥ (L *ᵥ a)) =
      form (effectiveMass ρ M C L) p +
        (form M (C *ᵥ b) + ρ * (b ⬝ᵥ (L *ᵥ b))) := by
  intro a₀ b
  let q := (effectiveMass ρ M C L)⁻¹ *ᵥ p
  have heq : p - C *ᵥ a₀ = M *ᵥ q ∧ ρ • (L *ᵥ a₀) = Cᵀ *ᵥ q :=
    optimal_equations hρ hM hL C p
  have hq : M⁻¹ *ᵥ (p - C *ᵥ a₀) = q := by
    let := hM.isUnit.invertible
    rw [heq.1, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  have hpair (x : κ → ℝ) :
      (p - C *ᵥ x) ⬝ᵥ q = p ⬝ᵥ q - ρ * (x ⬝ᵥ (L *ᵥ a₀)) := by
    rw [sub_dotProduct, dotProduct_comm (C *ᵥ x) q,
      ← Matrix.dotProduct_transpose_mulVec C x q, ← heq.2, dotProduct_smul, smul_eq_mul]
  have hd : C *ᵥ (a - a₀) = -((p - C *ᵥ a) - (p - C *ᵥ a₀)) := by
    rw [Matrix.mulVec_sub]
    abel
  dsimp only [b, form]
  rw [hd, Matrix.mulVec_neg, neg_dotProduct_neg,
    quad_sub hM.inv (p - C *ᵥ a) (p - C *ᵥ a₀), quad_sub hL a a₀,
    hq, hpair a, hpair a₀]
  dsimp only [q]
  ring

theorem minimum_cost (hρ : 0 < ρ) (hM : M.PosDef) (hL : L.PosDef)
    (C : Matrix ι κ ℝ) (p : ι → ℝ) :
    let M' := effectiveMass ρ M C L
    let a₀ := optimalPeriods ρ M C L p
    let cost := fun a : κ → ℝ =>
      ρ / 2 * (a ⬝ᵥ (L *ᵥ a)) + form M (p - C *ᵥ a) / 2
    (∀ a, form M' p / 2 ≤ cost a) ∧ cost a₀ = form M' p / 2 := by
  intro M' a₀ cost
  have hc (a : κ → ℝ) :
      cost a = (form M (p - C *ᵥ a) + ρ * (a ⬝ᵥ (L *ᵥ a))) / 2 := by
    dsimp only [cost]
    ring
  constructor
  · intro a
    rw [hc, cost_split hρ hM hL C p a]
    refine div_le_div_of_nonneg_right (le_add_of_nonneg_right ?_) (by norm_num)
    exact add_nonneg (quad_nonneg hM.inv (C *ᵥ (a - a₀)))
      (mul_nonneg hρ.le (quad_nonneg hL (a - a₀)))
  · rw [hc, cost_split hρ hM hL C p a₀]
    simp only [a₀, M', sub_self, Matrix.mulVec_zero, form, zero_dotProduct,
      mul_zero, add_zero]

theorem free_circulation {D : Region} {P : Flow →ₗ[ℝ] (κ → ℝ)}
    (h : D.ExactPeriods P) {e : κ → Flow}
    (he : ∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1)
    (hρ : 0 < ρ) {v : ι → Flow} (hv : ∀ i, v i ∈ sol)
    (hi : LinearIndependent ℝ (D.kirchhoff v)) (p : ι → ℝ) :
    let M := tensor ρ (D.kirchhoff v)
    let C := Region.coupling ρ v e
    let L := gram ℝ e
    let M' := effectiveMass ρ M C L
    M.PosDef ∧ L.PosDef ∧ M'.PosDef ∧
    (∀ u ∈ admissible D.set, moments ρ v u = p → form M' p / 2 ≤ kinetic ρ u) ∧
    ∃ u ∈ admissible D.set, moments ρ v u = p ∧ kinetic ρ u = form M' p / 2 := by
  intro M C L M'
  have hM : M.PosDef := tensor_pos hρ hi
  have hL : L.PosDef := by
    change (gram ℝ e).PosDef
    apply posDef_gram_of_linearIndependent
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    change synth e a = 0 at ha
    have hs := Region.periods_synth (P := P) (e := e) (fun k => (he k).2) a
    rw [ha, map_zero] at hs
    exact congrFun hs.symm i
  obtain ⟨lower, attain⟩ := minimum_cost hρ hM hL C p
  refine ⟨hM, hL, effectiveMass_pos hρ hM hL C, ?_, ?_⟩
  · intro u hu hp
    obtain ⟨_, _, _, _, hmin⟩ := D.hodge_law h he hρ hv hi p (P u)
    exact (lower (P u)).trans (hmin u hu rfl hp).1
  · obtain ⟨hu, _, hp, hk, _⟩ :=
      D.hodge_law h he hρ hv hi p (optimalPeriods ρ M C L p)
    exact ⟨_, hu, hp, hk.trans attain⟩

end Vortex.FreePeriods
end
