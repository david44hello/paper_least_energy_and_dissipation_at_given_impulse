-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Imports

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped RealInnerProductSpace Topology

namespace Vortex

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma transpose_eq_of_isHermitian {k : Type} {X : Matrix k k ℝ}
    (hX : X.IsHermitian) : Xᵀ = X := by
  change Xᴴ = X at hX
  ext i j
  have hij := congr_fun (congr_fun hX i) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hij

private lemma isHermitian_of_transpose_eq {k : Type} {X : Matrix k k ℝ}
    (hX : Xᵀ = X) : X.IsHermitian := by
  show Xᴴ = X
  ext i j
  have hij := congr_fun (congr_fun hX i) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hij

private lemma isUnit_det_of_posDef {k : Type} [Fintype k] [DecidableEq k]
    {X : Matrix k k ℝ} (hX : X.PosDef) : IsUnit X.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact hX.isUnit

private lemma mul_inv_of_posDef {k : Type} [Fintype k] [DecidableEq k]
    {X : Matrix k k ℝ} (hX : X.PosDef) : X * X⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  exact isUnit_det_of_posDef hX

private lemma inv_mul_of_posDef {k : Type} [Fintype k] [DecidableEq k]
    {X : Matrix k k ℝ} (hX : X.PosDef) : X⁻¹ * X = 1 := by
  apply Matrix.nonsing_inv_mul
  exact isUnit_det_of_posDef hX

private lemma dotProduct_mulVec_pos_of_posDef {k : Type} [Fintype k]
    {X : Matrix k k ℝ} (hX : X.PosDef) {v : k → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (X *ᵥ v) := by
  suffices 0 < star v ⬝ᵥ (X *ᵥ v) by simpa using this
  apply hX.dotProduct_mulVec_pos
  simpa using hv

private lemma finsupp_sum_eq_fintype_sum {k : Type} [Fintype k]
    (v : k →₀ ℝ) (g : k → ℝ → ℝ) (hg : ∀ j, g j 0 = 0) :
    v.sum g = ∑ j : k, g j (v j) := by
  rw [Finsupp.sum_fintype]
  exact hg

private lemma posDef_of_dotProduct_mulVec_pos {k : Type} [Fintype k]
    {X : Matrix k k ℝ} (hH : X.IsHermitian)
    (hpos : ∀ v : k → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (X *ᵥ v)) : X.PosDef := by
  refine ⟨hH, ?_⟩
  intro v hv
  have hv' : (v : k → ℝ) ≠ 0 := by
    intro h0
    apply hv
    ext i
    simpa using congr_fun h0 i
  have h1 : 0 < (v : k → ℝ) ⬝ᵥ (X *ᵥ (v : k → ℝ)) := hpos (v : k → ℝ) hv'
  refine lt_of_lt_of_eq h1 ?_
  have h2 : (v.sum fun i xi => v.sum fun j xj => xi * X i j * xj) =
      (v : k → ℝ) ⬝ᵥ (X *ᵥ (v : k → ℝ)) := by
    rw [finsupp_sum_eq_fintype_sum]
    · calc (∑ i : k, v.sum fun j xj => v i * X i j * xj)
          = ∑ i : k, ∑ j : k, v i * X i j * v j := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [finsupp_sum_eq_fintype_sum]
              intro j
              simp
        _ = ∑ i : k, v i * ∑ j : k, X i j * v j := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [mul_assoc]
        _ = (v : k → ℝ) ⬝ᵥ (X *ᵥ (v : k → ℝ)) := by
              simp [dotProduct, Matrix.mulVec]
    · intro i
      rw [finsupp_sum_eq_fintype_sum]
      · simp
      · intro j
        simp
  simpa using h2.symm

omit [DecidableEq m] [DecidableEq n] in
private lemma fromBlocks_mulVec_elim (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) (u : m → ℝ) (v : n → ℝ) :
    fromBlocks A B C D *ᵥ Sum.elim u v = Sum.elim (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  simp [Matrix.fromBlocks_mulVec, Function.comp_def]

omit [DecidableEq m] [DecidableEq n] in
private lemma dotProduct_elim (u₁ u₂ : m → ℝ) (v₁ v₂ : n → ℝ) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_mulVec_transpose {k l : Type} [Fintype k] [Fintype l]
    (a : k → ℝ) (X : Matrix k l ℝ) (b : l → ℝ) :
    a ⬝ᵥ (X *ᵥ b) = (Xᵀ *ᵥ a) ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma posDef_topLeft (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (h : (fromBlocks A B Bᵀ D).PosDef) : A.PosDef := by
  have hsub : (fromBlocks A B Bᵀ D).submatrix Sum.inl Sum.inl = A := by
    ext i j
    simp
  rw [← hsub]
  apply h.submatrix
  exact Sum.inl_injective

omit [DecidableEq n] in
private lemma schur_posDef (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (h : (fromBlocks A B Bᵀ D).PosDef) (hA : A.PosDef) :
    (D - Bᵀ * A⁻¹ * B).PosDef := by
  have hM_symm : (fromBlocks A B Bᵀ D)ᵀ = fromBlocks A B Bᵀ D :=
    transpose_eq_of_isHermitian h.isHermitian
  have hD_symm : Dᵀ = D := by
    ext i j
    have hij := congr_fun (congr_fun hM_symm (Sum.inr i)) (Sum.inr j)
    simpa using hij
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ :=
    transpose_eq_of_isHermitian hA.inv.isHermitian
  have hS_symm : (D - Bᵀ * A⁻¹ * B)ᵀ = D - Bᵀ * A⁻¹ * B := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hD_symm, hAinv_symm, ← Matrix.mul_assoc]
  refine posDef_of_dotProduct_mulVec_pos (isHermitian_of_transpose_eq hS_symm) ?_
  intro v hv
  let w : m ⊕ n → ℝ := Sum.elim (-(A⁻¹ *ᵥ (B *ᵥ v))) v
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    ext j
    have hj := congr_fun hw0 (Sum.inr j)
    simpa [w] using hj
  have hMw : fromBlocks A B Bᵀ D *ᵥ w = Sum.elim (0 : m → ℝ) ((D - Bᵀ * A⁻¹ * B) *ᵥ v) := by
    dsimp only [w]
    rw [fromBlocks_mulVec_elim]
    have htop : A *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ v))) + B *ᵥ v = 0 := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, mul_inv_of_posDef hA,
        Matrix.one_mulVec, neg_add_cancel]
    have hbot : Bᵀ *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ v))) + D *ᵥ v = (D - Bᵀ * A⁻¹ * B) *ᵥ v := by
      calc Bᵀ *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ v))) + D *ᵥ v
          = -(Bᵀ *ᵥ (A⁻¹ *ᵥ (B *ᵥ v))) + D *ᵥ v := by rw [Matrix.mulVec_neg]
        _ = -((Bᵀ * A⁻¹) *ᵥ (B *ᵥ v)) + D *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = -((Bᵀ * A⁻¹ * B) *ᵥ v) + D *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = D *ᵥ v - (Bᵀ * A⁻¹ * B) *ᵥ v := by rw [neg_add_eq_sub]
        _ = (D - Bᵀ * A⁻¹ * B) *ᵥ v := by rw [Matrix.sub_mulVec]
    rw [htop, hbot]
  have hquad : w ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ w) = v ⬝ᵥ ((D - Bᵀ * A⁻¹ * B) *ᵥ v) := by
    rw [hMw]
    dsimp only [w]
    rw [dotProduct_elim, dotProduct_zero, zero_add]
  rw [← hquad]
  exact dotProduct_mulVec_pos_of_posDef h hw

private lemma schur_quad_eq (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (h : (fromBlocks A B Bᵀ D).PosDef) (hA : A.PosDef)
    (hS : (D - Bᵀ * A⁻¹ * B).PosDef) (x : m → ℝ) (y : n → ℝ) :
    let M := fromBlocks A B Bᵀ D
    let S := D - Bᵀ * A⁻¹ * B
    let z := y - Bᵀ *ᵥ (A⁻¹ *ᵥ x)
    let p := Sum.elim x y
    p ⬝ᵥ (M⁻¹ *ᵥ p) = x ⬝ᵥ (A⁻¹ *ᵥ x) + z ⬝ᵥ (S⁻¹ *ᵥ z) := by
  intro M S z p
  have hM : M.PosDef := h
  let v : n → ℝ := S⁻¹ *ᵥ z
  let u : m → ℝ := A⁻¹ *ᵥ (x - B *ᵥ v)
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ :=
    transpose_eq_of_isHermitian hA.inv.isHermitian
  have hSv : S *ᵥ v = z := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, mul_inv_of_posDef hS, Matrix.one_mulVec]
  have hMuv : M *ᵥ Sum.elim u v = p := by
    dsimp only [M, p]
    rw [fromBlocks_mulVec_elim]
    have htop : A *ᵥ u + B *ᵥ v = x := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, mul_inv_of_posDef hA, Matrix.one_mulVec, sub_add_cancel]
    have hbot : Bᵀ *ᵥ u + D *ᵥ v = y := by
      have hsub : Bᵀ *ᵥ (A⁻¹ *ᵥ (B *ᵥ v)) = (Bᵀ * A⁻¹ * B) *ᵥ v := by
        calc Bᵀ *ᵥ (A⁻¹ *ᵥ (B *ᵥ v))
            = (Bᵀ * A⁻¹) *ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = (Bᵀ * A⁻¹ * B) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      have hSv' : D *ᵥ v - (Bᵀ * A⁻¹ * B) *ᵥ v = y - Bᵀ *ᵥ (A⁻¹ *ᵥ x) := by
        rw [← Matrix.sub_mulVec]
        exact hSv
      dsimp only [u]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hsub]
      calc Bᵀ *ᵥ (A⁻¹ *ᵥ x) - (Bᵀ * A⁻¹ * B) *ᵥ v + D *ᵥ v
          = Bᵀ *ᵥ (A⁻¹ *ᵥ x) + (D *ᵥ v - (Bᵀ * A⁻¹ * B) *ᵥ v) := by abel
        _ = Bᵀ *ᵥ (A⁻¹ *ᵥ x) + (y - Bᵀ *ᵥ (A⁻¹ *ᵥ x)) := by rw [hSv']
        _ = y := by abel
    rw [htop, hbot]
  have hMinvp : M⁻¹ *ᵥ p = Sum.elim u v := by
    rw [← hMuv, Matrix.mulVec_mulVec, inv_mul_of_posDef hM, Matrix.one_mulVec]
  have hcross : x ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ v)) = (Bᵀ *ᵥ (A⁻¹ *ᵥ x)) ⬝ᵥ v := by
    rw [dotProduct_mulVec_transpose, hAinv_symm, dotProduct_mulVec_transpose]
  rw [hMinvp]
  dsimp only [p]
  rw [dotProduct_elim]
  dsimp only [u]
  rw [Matrix.mulVec_sub, dotProduct_sub, hcross]
  calc x ⬝ᵥ (A⁻¹ *ᵥ x) - (Bᵀ *ᵥ (A⁻¹ *ᵥ x)) ⬝ᵥ v + y ⬝ᵥ v
      = x ⬝ᵥ (A⁻¹ *ᵥ x) + (y ⬝ᵥ v - (Bᵀ *ᵥ (A⁻¹ *ᵥ x)) ⬝ᵥ v) := by ring
    _ = x ⬝ᵥ (A⁻¹ *ᵥ x) + (y - Bᵀ *ᵥ (A⁻¹ *ᵥ x)) ⬝ᵥ v := by rw [sub_dotProduct]
    _ = x ⬝ᵥ (A⁻¹ *ᵥ x) + z ⬝ᵥ (S⁻¹ *ᵥ z) := rfl

/-- Inverse block form, with the residual detecting strict improvement. -/
theorem schur_penalty (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (h : (fromBlocks A B Bᵀ D).PosDef) (x : m → ℝ) (y : n → ℝ) :
    let M := fromBlocks A B Bᵀ D
    let S := D - Bᵀ * A⁻¹ * B
    let z := y - Bᵀ *ᵥ (A⁻¹ *ᵥ x)
    let p := Sum.elim x y
    A.PosDef ∧ S.PosDef ∧
      p ⬝ᵥ (M⁻¹ *ᵥ p) = x ⬝ᵥ (A⁻¹ *ᵥ x) + z ⬝ᵥ (S⁻¹ *ᵥ z) ∧
      x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ p ⬝ᵥ (M⁻¹ *ᵥ p) ∧
      (x ⬝ᵥ (A⁻¹ *ᵥ x) < p ⬝ᵥ (M⁻¹ *ᵥ p) ↔ z ≠ 0) := by
  intro M S z p
  have hA : A.PosDef := posDef_topLeft A B D h
  have hS : S.PosDef := schur_posDef A B D h hA
  have hEq : p ⬝ᵥ (M⁻¹ *ᵥ p) = x ⬝ᵥ (A⁻¹ *ᵥ x) + z ⬝ᵥ (S⁻¹ *ᵥ z) :=
    schur_quad_eq A B D h hA hS x y
  have hz_nonneg : 0 ≤ z ⬝ᵥ (S⁻¹ *ᵥ z) := by
    by_cases hz : z = 0
    · rw [hz, zero_dotProduct]
    · exact le_of_lt (dotProduct_mulVec_pos_of_posDef hS.inv hz)
  refine ⟨hA, hS, hEq, ?_, ?_⟩
  · rw [hEq]
    linarith
  · rw [hEq]
    constructor
    · intro hlt hz
      rw [hz, zero_dotProduct, add_zero] at hlt
      exact lt_irrefl _ hlt
    · intro hz
      have hpos : 0 < z ⬝ᵥ (S⁻¹ *ᵥ z) := dotProduct_mulVec_pos_of_posDef hS.inv hz
      linarith

end Vortex
end
