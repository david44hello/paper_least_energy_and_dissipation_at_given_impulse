-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Circulation
public import Vortex.Solenoidal

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Torus

set_option autoImplicit false

variable {D : Region}

theorem axial_mass_eq (η : Cutoff D) (o : X) (ρ : ℝ) :
    η.virtual o ρ (Sum.inl 2) (Sum.inl 2) =
      ρ * ‖D.lift (η.tests o (Sum.inl 2))‖ ^ 2 := by
  simp only [Cutoff.virtual, tensor, Matrix.smul_apply, smul_eq_mul,
    gram_apply, real_inner_self_eq_norm_sq, Region.kirchhoff]

theorem axial_mass_pos (η : Cutoff D) (o : X) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ρ * ‖D.lift (η.tests o (Sum.inl 2))‖ ^ 2 := by
  rw [← axial_mass_eq]
  exact (η.positive o hρ).diag_pos (i := Sum.inl 2)

private theorem single_mode (ρ : ℝ) (v : Fin 1 → Flow) (p : Fin 1 → ℝ) :
    let M := ρ * ‖v 0‖ ^ 2
    leastField ρ v p = (p 0 / M) • v 0 ∧
    form (tensor ρ v) p / 2 = p 0 ^ 2 / (2 * M) := by
  have hi : ((tensor ρ v)⁻¹ *ᵥ p) 0 = p 0 / (ρ * ‖v 0‖ ^ 2) := by
    simp only [Matrix.inv_subsingleton, mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.diagonal_apply_eq, Ring.inverse_eq_inv, tensor, Matrix.smul_apply,
      smul_eq_mul, gram_apply, real_inner_self_eq_norm_sq, div_eq_mul_inv]
    exact mul_comm _ _
  dsimp only
  constructor
  · rw [leastField, synth, Fin.sum_univ_one, hi]
  · rw [form, dotProduct, Fin.sum_univ_one, hi, ← mul_div_assoc, div_div,
      pow_two (p 0), mul_comm _ (2 : ℝ)]

variable {P : Flow →ₗ[ℝ] (Fin 1 → ℝ)} {e : Fin 1 → Flow}
  (hex : D.ExactPeriods P)
  (he : ∀ j, e j ∈ D.harmonic ∧ P (e j) = Pi.single j 1)
  (η : Cutoff D) (o : X) {ρ : ℝ} (hρ : 0 < ρ)

include hex he hρ

/-- The unique minimum at prescribed circulation and axial impulse. -/
theorem axial_minimum (a I : ℝ) :
    let t := η.tests o (Sum.inl 2)
    let k := D.lift t
    let M := ρ * ‖k‖ ^ 2
    let L := ‖e 0‖ ^ 2
    let I₁ := η.impulse o ρ (e 0) (Sum.inl 2)
    let u₀ := a • e 0 + ((I - a * I₁) / M) • k
    let B := ρ / 2 * a ^ 2 * L + (I - a * I₁) ^ 2 / (2 * M)
    u₀ ∈ admissible D.set ∧ P u₀ 0 = a ∧
    η.impulse o ρ u₀ (Sum.inl 2) = I ∧ kinetic ρ u₀ = B ∧
    ∀ u ∈ admissible D.set, P u 0 = a → η.impulse o ρ u (Sum.inl 2) = I →
      B ≤ kinetic ρ u ∧ (kinetic ρ u = B ↔ u = u₀) := by
  let z : Six := Sum.inl 2
  let v : Fin 1 → Flow := fun _ => η.tests o z
  let p : Fin 1 → ℝ := fun _ => I
  let q : Fin 1 → ℝ := fun _ => a
  have hv (i : Fin 1) : v i ∈ sol := η.test_sol Solenoidal.div_curl o z
  have hi : LinearIndependent ℝ (D.kirchhoff v) :=
    (D.lift_independent (η.test_agrees o)).comp (fun _ : Fin 1 => z)
      (Function.injective_of_subsingleton _)
  have scalar (f g : Fin 1 → ℝ) : f = g ↔ f 0 = g 0 := by
    rw [funext_iff, Fin.forall_fin_one]
  have hI (w : Flow) : moments ρ v w 0 = η.impulse o ρ w z :=
    (congrFun (η.impulse_eq o ρ w) z).symm
  have hd : (p - Region.coupling ρ v e *ᵥ q) 0 =
      I - a * η.impulse o ρ (e 0) z := by
    simp only [Pi.sub_apply, Region.coupling, mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, p, q, hI]
    rw [mul_comm _ a]
  have hL : ρ / 2 * (q ⬝ᵥ (gram ℝ e *ᵥ q)) =
      ρ / 2 * a ^ 2 * ‖e 0‖ ^ 2 := by
    simp only [q, mulVec, dotProduct, Fin.sum_univ_one, gram_apply,
      real_inner_self_eq_norm_sq]
    ring
  obtain ⟨hf, hc⟩ := single_mode ρ (D.kirchhoff v) (p - Region.coupling ρ v e *ᵥ q)
  have h := Region.hodge_law hex he hρ hv hi p q
  simp only [hf, hc, hd, hL, scalar, hI, synth, Fin.sum_univ_one] at h
  exact h

/-- Corollary 2 with the exact harmonic inductance and axial virtual mass. -/
theorem axial_bound {u : Flow} (hu : u ∈ admissible D.set) :
    let t := η.tests o (Sum.inl 2)
    let k := D.lift t
    let M := ρ * ‖k‖ ^ 2
    let L := ‖e 0‖ ^ 2
    let I₁ := η.impulse o ρ (e 0) (Sum.inl 2)
    let a := P u 0
    let I := η.impulse o ρ u (Sum.inl 2)
    let B := ρ / 2 * a ^ 2 * L + (I - a * I₁) ^ 2 / (2 * M)
    B ≤ kinetic ρ u ∧
    (kinetic ρ u = B ↔ u = a • e 0 + ((I - a * I₁) / M) • k) := by
  obtain ⟨_, _, _, _, hmin⟩ :=
    axial_minimum hex he η o hρ (P u 0) (η.impulse o ρ u (Sum.inl 2))
  exact hmin u hu rfl rfl

/-- Matched axial impulse gives the pure harmonic minimizer. -/
theorem matched (a : ℝ) :
    let I₁ := η.impulse o ρ (e 0) (Sum.inl 2)
    let u₀ := a • e 0
    let B := ρ / 2 * a ^ 2 * ‖e 0‖ ^ 2
    u₀ ∈ admissible D.set ∧ P u₀ 0 = a ∧
    η.impulse o ρ u₀ (Sum.inl 2) = a * I₁ ∧ kinetic ρ u₀ = B ∧
    ∀ u ∈ admissible D.set, P u 0 = a → η.impulse o ρ u (Sum.inl 2) = a * I₁ →
      B ≤ kinetic ρ u ∧ (kinetic ρ u = B ↔ u = u₀) := by
  simpa only [sub_self, zero_div, zero_smul, add_zero, pow_two, zero_mul] using
    axial_minimum hex he η o hρ a (a * η.impulse o ρ (e 0) (Sum.inl 2))

end Vortex.Torus
end
