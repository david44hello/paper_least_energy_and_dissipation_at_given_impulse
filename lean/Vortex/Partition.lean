-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Helicity

@[expose] public section
noncomputable section

open Matrix

namespace Vortex.Partition

private theorem solve_iff {A : Matrix Axis Axis ℝ} (h : A.PosDef)
    {x q : Axis → ℝ} : A⁻¹ *ᵥ x = q ↔ x = A *ᵥ q := by
  let := h.isUnit.invertible
  constructor
  · intro e
    rw [← e, mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec]
  · intro e
    rw [e, mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec]

variable {κ : Type*} [Fintype κ] {J : κ → Matrix Axis Axis ℝ}

private theorem sum_action (J : κ → Matrix Axis Axis ℝ) (q : Axis → ℝ) :
    (∑ i, J i) *ᵥ q = ∑ i, J i *ᵥ q := by
  funext k
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The optimal impulse assigned to each component. -/
def optimal (J : κ → Matrix Axis Axis ℝ) (I : Axis → ℝ) (i : κ) : Axis → ℝ :=
  J i *ᵥ ((∑ j, J j)⁻¹ *ᵥ I)

theorem optimal_solve (hJ : ∀ i, (J i).PosDef) (I : Axis → ℝ) (i : κ) :
    (J i)⁻¹ *ᵥ optimal J I i = (∑ j, J j)⁻¹ *ᵥ I :=
  (solve_iff (hJ i)).mpr rfl

variable [Nonempty κ]

theorem total_pos (hJ : ∀ i, (J i).PosDef) : (∑ i, J i).PosDef := by
  classical
  have aux (s : Finset κ) : s.Nonempty → (∑ i ∈ s, J i).PosDef := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro _
      rw [Finset.sum_insert hi]
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using hJ i
      · exact (hJ i).add_posSemidef (ih hs).posSemidef
  exact aux Finset.univ Finset.univ_nonempty

theorem optimal_sum (hJ : ∀ i, (J i).PosDef) (I : Axis → ℝ) :
    (∑ i, optimal J I i) = I := by
  let := (total_pos hJ).isUnit.invertible
  unfold optimal
  rw [← sum_action, mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec]

variable {I : Axis → ℝ} {p : κ → Axis → ℝ}

/-- Exact excess cost of an arbitrary impulse partition. -/
theorem cost_split (hJ : ∀ i, (J i).PosDef) (hp : (∑ i, p i) = I) :
    (∑ i, form (J i) (p i)) = form (∑ i, J i) I +
      ∑ i, form (J i) (p i - optimal J I i) := by
  let q := (∑ i, J i)⁻¹ *ᵥ I
  have hd (x : κ → Axis → ℝ) :
      (∑ i, x i ⬝ᵥ q) = (∑ i, x i) ⬝ᵥ q := by
    simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have he (i : κ) : form (J i) (p i - optimal J I i) =
      form (J i) (p i) - 2 * (p i ⬝ᵥ q) + optimal J I i ⬝ᵥ q := by
    have hs : optimal J I i ⬝ᵥ ((J i)⁻¹ *ᵥ p i) =
        p i ⬝ᵥ ((J i)⁻¹ *ᵥ optimal J I i) := by
      simpa only [star_trivial] using
        (hJ i).inv.isHermitian.star_dotProduct_mulVec_comm (optimal J I i) (p i)
    have hq : (J i)⁻¹ *ᵥ optimal J I i = q := optimal_solve hJ I i
    unfold form
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs, hq]
    ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hd, hp, optimal_sum hJ I]
  dsimp only [q, form]
  ring

/-- A feasible partition is optimal exactly when all inverse-weighted
component impulses coincide. -/
theorem optimal_iff (hJ : ∀ i, (J i).PosDef) (hp : (∑ i, p i) = I) :
    p = optimal J I ↔ ∀ i j, (J i)⁻¹ *ᵥ p i = (J j)⁻¹ *ᵥ p j := by
  constructor
  · intro h i j
    rw [h, optimal_solve hJ I i, optimal_solve hJ I j]
  · intro h
    obtain ⟨k⟩ := (inferInstance : Nonempty κ)
    let q := (J k)⁻¹ *ᵥ p k
    have he (i : κ) : p i = J i *ᵥ q := (solve_iff (hJ i)).mp (h i k)
    have hq : (∑ i, J i)⁻¹ *ᵥ I = q := by
      apply (solve_iff (total_pos hJ)).mpr
      rw [sum_action, ← hp]
      exact Finset.sum_congr rfl fun i _ => he i
    funext i
    rw [optimal, hq]
    exact he i

/-- Sharp partition inequality for any common positive factor.
For dissipation take `c = 4 * μ / ρ ^ 2`. -/
theorem comparison (hJ : ∀ i, (J i).PosDef) {c : ℝ} (hc : 0 < c)
    (hp : (∑ i, p i) = I) :
    let m := c * form (∑ i, J i) I
    let s := ∑ i, c * form (J i) (p i)
    m ≤ s ∧ (s = m ↔ p = optimal J I) ∧
    (s = m ↔ ∀ i j, (J i)⁻¹ *ᵥ p i = (J j)⁻¹ *ᵥ p j) ∧
    (m < s ↔ ∃ i j, (J i)⁻¹ *ᵥ p i ≠ (J j)⁻¹ *ᵥ p j) := by
  intro m s
  have hd : s = m + c * ∑ i, form (J i) (p i - optimal J I i) := by
    dsimp only [s, m]
    rw [← Finset.mul_sum, cost_split hJ hp, mul_add]
  have hn (i : κ) (_hi : i ∈ Finset.univ) :
      0 ≤ form (J i) (p i - optimal J I i) :=
    Helicity.form_nonneg (hJ i) (p i - optimal J I i)
  have hl : m ≤ s := by
    rw [hd]
    exact le_add_of_nonneg_right (mul_nonneg hc.le (Finset.sum_nonneg hn))
  have hu : s = m ↔ p = optimal J I := by
    constructor
    · intro he
      funext i
      by_contra hi
      have hpos := Helicity.form_pos (hJ i) (sub_ne_zero.mpr hi)
      have hsum := hpos.trans_le (Finset.single_le_sum hn (Finset.mem_univ i))
      exact (lt_add_of_pos_right m (mul_pos hc hsum)).ne (he.symm.trans hd)
    · intro he
      rw [hd, he]
      simp [form]
  have he := hu.trans (optimal_iff hJ hp)
  have ht : m < s ↔ ¬ ∀ i j, (J i)⁻¹ *ᵥ p i = (J j)⁻¹ *ᵥ p j :=
    lt_iff_le_and_ne.trans ((and_iff_right hl).trans (not_congr (eq_comm.trans he)))
  exact ⟨hl, hu, he, by simpa only [not_forall] using ht⟩

/-- The union cost is the attained minimum over all impulse partitions. -/
theorem minimum (hJ : ∀ i, (J i).PosDef) {c : ℝ} (hc : 0 < c) (I : Axis → ℝ) :
    let m := c * form (∑ i, J i) I
    let cost := fun x : κ → Axis → ℝ => ∑ i, c * form (J i) (x i)
    (∑ i, optimal J I i) = I ∧ cost (optimal J I) = m ∧
    IsLeast {s : ℝ | ∃ x : κ → Axis → ℝ, (∑ i, x i) = I ∧ cost x = s} m := by
  intro m cost
  have hs := optimal_sum hJ I
  have he : cost (optimal J I) = m := (comparison hJ hc hs).2.1.mpr rfl
  exact ⟨hs, he, ⟨⟨optimal J I, hs, he⟩, by
    rintro s ⟨x, hx, rfl⟩
    exact (comparison hJ hc hx).1⟩⟩

end Vortex.Partition
end
