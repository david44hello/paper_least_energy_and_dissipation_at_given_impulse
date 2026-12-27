-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.FreePeriods
public import Vortex.Circulation
public import Vortex.Solenoidal

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.FreeSharp

set_option autoImplicit false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ρ : ℝ} {M : Matrix ι ι ℝ} {L : Matrix κ κ ℝ}

/-- The period cost has a unique minimizer. -/
theorem minimum_cost (hρ : 0 < ρ) (hM : M.PosDef) (hL : L.PosDef)
    (C : Matrix ι κ ℝ) (p : ι → ℝ) (a : κ → ℝ) :
    let M' := FreePeriods.effectiveMass ρ M C L
    let a₀ := FreePeriods.optimalPeriods ρ M C L p
    let cost := ρ / 2 * (a ⬝ᵥ (L *ᵥ a)) + form M (p - C *ᵥ a) / 2
    form M' p / 2 ≤ cost ∧ (cost = form M' p / 2 ↔ a = a₀) := by
  intro M' a₀ cost
  by_cases ha : a = a₀
  · have heq : cost = form M' p / 2 := by
      dsimp only [cost]
      rw [ha]
      exact (FreePeriods.minimum_cost hρ hM hL C p).2
    exact ⟨heq.ge, iff_of_true heq ha⟩
  · have hm : 0 ≤ form M (C *ᵥ (a - a₀)) := by
      simpa only [form, star_trivial] using
        hM.inv.posSemidef.dotProduct_mulVec_nonneg (C *ᵥ (a - a₀))
    have hl : 0 < (a - a₀) ⬝ᵥ (L *ᵥ (a - a₀)) := by
      simpa only [star_trivial] using
        hL.dotProduct_mulVec_pos (sub_ne_zero.mpr ha)
    have hc : cost = (form M (p - C *ᵥ a) + ρ * (a ⬝ᵥ (L *ᵥ a))) / 2 := by
      dsimp only [cost]
      ring
    have hlt : form M' p / 2 < cost := by
      rw [hc, FreePeriods.cost_split hρ hM hL C p a]
      exact div_lt_div_of_pos_right
        (lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos hm (mul_pos hρ hl)))
        (by norm_num)
    exact ⟨hlt.le, iff_of_false hlt.ne' ha⟩

/-- Free circulation strictly lowers the minimum exactly when the optimal
period vector is nonzero. -/
theorem lowering (hρ : 0 < ρ) (hM : M.PosDef) (hL : L.PosDef)
    (C : Matrix ι κ ℝ) (p : ι → ℝ) :
    let M' := FreePeriods.effectiveMass ρ M C L
    let a₀ := FreePeriods.optimalPeriods ρ M C L p
    form M' p / 2 ≤ form M p / 2 ∧
    (form M' p / 2 = form M p / 2 ↔ a₀ = 0) ∧
    (form M' p / 2 < form M p / 2 ↔ a₀ ≠ 0) := by
  intro M' a₀
  have hz : form M' p / 2 ≤ form M p / 2 ∧
      (form M p / 2 = form M' p / 2 ↔ 0 = a₀) := by
    simpa only [Matrix.mulVec_zero, zero_dotProduct, mul_zero, zero_add, sub_zero]
      using minimum_cost hρ hM hL C p 0
  have heq : form M' p / 2 = form M p / 2 ↔ a₀ = 0 :=
    eq_comm.trans (hz.2.trans eq_comm)
  exact ⟨hz.1, heq,
    lt_iff_le_and_ne.trans ((and_iff_right hz.1).trans (not_congr heq))⟩

theorem optimalPeriods_eq_zero_iff (hρ : 0 < ρ) (hM : M.PosDef) (hL : L.PosDef)
    (C : Matrix ι κ ℝ) (p : ι → ℝ) :
    FreePeriods.optimalPeriods ρ M C L p = 0 ↔
      Cᵀ *ᵥ ((FreePeriods.effectiveMass ρ M C L)⁻¹ *ᵥ p) = 0 := by
  constructor
  · intro ha
    rw [← (FreePeriods.optimal_equations hρ hM hL C p).2, ha,
      Matrix.mulVec_zero, smul_zero]
  · intro hc
    rw [FreePeriods.optimalPeriods, hc, Matrix.mulVec_zero, smul_zero]

/-- The sharp free-circulation law with the unique attaining field and its
periods recovered from the prescribed moments. -/
theorem free_circulation {D : Region} {P : Flow →ₗ[ℝ] (κ → ℝ)}
    (h : D.ExactPeriods P) {e : κ → Flow}
    (he : ∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1)
    (hρ : 0 < ρ) {v : ι → Flow} (hv : ∀ i, v i ∈ sol)
    (hi : LinearIndependent ℝ (D.kirchhoff v)) (p : ι → ℝ) :
    let M := tensor ρ (D.kirchhoff v)
    let C := Region.coupling ρ v e
    let L := gram ℝ e
    let M' := FreePeriods.effectiveMass ρ M C L
    let a₀ := FreePeriods.optimalPeriods ρ M C L p
    let u₀ := synth e a₀ + leastField ρ (D.kirchhoff v) (p - C *ᵥ a₀)
    M.PosDef ∧ L.PosDef ∧ M'.PosDef ∧
    form M' p / 2 ≤ form M p / 2 ∧
    (form M' p / 2 = form M p / 2 ↔ a₀ = 0) ∧
    (form M' p / 2 < form M p / 2 ↔ a₀ ≠ 0) ∧
    u₀ ∈ admissible D.set ∧ P u₀ = a₀ ∧ moments ρ v u₀ = p ∧
    kinetic ρ u₀ = form M' p / 2 ∧
    ∀ u ∈ admissible D.set, moments ρ v u = p →
      form M' p / 2 ≤ kinetic ρ u ∧ (kinetic ρ u = form M' p / 2 ↔ u = u₀) := by
  intro M C L M' a₀ u₀
  obtain ⟨hM, hL, hM', lower, _⟩ :=
    FreePeriods.free_circulation h he hρ hv hi p
  obtain ⟨hle, heq, hlt⟩ := lowering hρ hM hL C p
  obtain ⟨hu₀, ha₀, hp₀, hc₀, hmin⟩ := D.hodge_law h he hρ hv hi p a₀
  have hopt := (FreePeriods.minimum_cost hρ hM hL C p).2
  have hk₀ : kinetic ρ u₀ = form M' p / 2 := hc₀.trans hopt
  refine ⟨hM, hL, hM', hle, heq, hlt, hu₀, ha₀, hp₀, hk₀, ?_⟩
  intro u hu hp
  refine ⟨lower u hu hp, ?_⟩
  constructor
  · intro hk
    obtain ⟨_, _, _, _, hfix⟩ := D.hodge_law h he hρ hv hi p (P u)
    obtain ⟨hbound, hiff⟩ := minimum_cost hρ hM hL C p (P u)
    have ha : P u = a₀ :=
      hiff.mp (le_antisymm ((hfix u hu rfl hp).1.trans hk.le) hbound)
    exact (hmin u hu ha hp).2.mp (hk.trans hopt.symm)
  · intro hu'
    rw [hu']
    exact hk₀

/-- The sharp free-circulation bound for distributional impulse, with
explicit attainment, uniqueness and the comparison to zero circulation. -/
theorem _root_.Vortex.Cutoff.free_circulation {D : Region} (η : Cutoff D)
    {P : Flow →ₗ[ℝ] (κ → ℝ)} (hex : D.ExactPeriods P)
    {e : κ → Flow} (he : ∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1)
    (o : X) (hρ : 0 < ρ) (p : Six → ℝ) :
    let M := η.virtual o ρ
    let C : Matrix Six κ ℝ := Matrix.of fun i j => η.impulse o ρ (e j) i
    let L := gram ℝ e
    let M' := FreePeriods.effectiveMass ρ M C L
    let a₀ := FreePeriods.optimalPeriods ρ M C L p
    let u₀ := synth e a₀ + leastField ρ (D.kirchhoff (η.tests o)) (p - C *ᵥ a₀)
    M.PosDef ∧ L.PosDef ∧ M'.PosDef ∧
    form M' p / 2 ≤ form M p / 2 ∧
    (form M' p / 2 = form M p / 2 ↔ a₀ = 0) ∧
    (form M' p / 2 < form M p / 2 ↔ a₀ ≠ 0) ∧
    u₀ ∈ admissible D.set ∧ P u₀ = a₀ ∧ η.impulse o ρ u₀ = p ∧
    kinetic ρ u₀ = form M' p / 2 ∧
    ∀ u ∈ admissible D.set, η.impulse o ρ u = p →
      form M' p / 2 ≤ kinetic ρ u ∧ (kinetic ρ u = form M' p / 2 ↔ u = u₀) := by
  simp only [Cutoff.impulse_eq]
  exact FreeSharp.free_circulation hex he hρ (η.test_sol Solenoidal.div_curl o)
    (D.lift_independent (η.test_agrees o)) p

end Vortex.FreeSharp
end
