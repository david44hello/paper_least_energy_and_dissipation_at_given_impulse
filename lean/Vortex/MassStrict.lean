-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.BodyMass

@[expose] public section
noncomputable section

open MeasureTheory Matrix Filter
open scoped InnerProductSpace

namespace Vortex.Cutoff

variable {D : Region} (η : Cutoff D) (o : X) {ρ : ℝ}

/-- The translational added mass is positive definite. -/
theorem added_translation_pos (hρ : 0 < ρ) :
    ((η.addedMass o ρ).submatrix Sum.inl Sum.inl).PosDef := by
  let k := fun i : Axis => D.kirchhoff (η.tests o) (.inl i)
  have hM : (tensor ρ k).PosDef := by
    change ((η.virtual o ρ).submatrix Sum.inl Sum.inl).PosDef
    apply (η.positive o hρ).submatrix
    exact Sum.inl_injective
  have hs (i : Axis) : k i ∈ sol :=
    (D.lift_mem (η.test_sol Solenoidal.div_curl o (.inl i))).1
  have ho (i : Axis) : k i ∈ D.insideᗮ := by
    apply D.gradients_inside (k i) (fun y => ⟪unitVec i, y⟫_ℝ)
    · filter_upwards [D.lift_agrees (η.test_agrees o (.inl i))] with x hx hD
      rw [grad_linear]
      exact hx hD
    · exact contDiff_const.inner ℝ contDiff_id
  change (tensor ρ (fun i => k i - D.core (k i))).PosDef
  apply tensor_pos hρ
  apply Fintype.linearIndependent_iff.mpr
  intro q h i
  have he : synth k q = synth (fun j => D.core (k j)) q := by
    simpa only [synth, smul_sub, Finset.sum_sub_distrib, sub_eq_zero] using h
  have hc : synth k q ∈ vanish D.setᶜ := by
    rw [he]
    exact synth_mem (v := fun j => D.core (k j)) (fun j => D.core_confined (k j)) q
  have hi : synth k q ∈ D.inside := ⟨synth_mem hs q, hc⟩
  have hz := Submodule.inner_right_of_mem_orthogonal hi (synth_mem ho q)
  suffices q = 0 from congrFun this i
  by_contra hq
  have hp := hM.dotProduct_mulVec_pos hq
  rw [star_trivial, tensor_pairing, hz, mul_zero] at hp
  exact lt_irrefl _ hp

/-- Removing the displaced mass of any subset of the region preserves
strict positivity of the translational virtual mass. -/
theorem translation_mass_strict (hρ : 0 < ρ) {B : Set X} (hB : B ⊆ D.set) :
    (tensor ρ (fun i : Axis => D.kirchhoff (η.tests o) (.inl i)) -
      (ρ * volume.real B) • (1 : Matrix Axis Axis ℝ)).PosDef := by
  have ha := η.added_translation_pos o hρ
  rw [← η.virtual_sub_body] at ha
  change ((η.virtual o ρ).submatrix Sum.inl Sum.inl -
    (η.bodyMass o ρ).submatrix Sum.inl Sum.inl).PosDef at ha
  rw [η.body_translation] at ha
  have hv : volume.real B ≤ volume.real D.set :=
    ENNReal.toReal_mono D.bounded.measure_lt_top.ne (measure_mono hB)
  have hI : (1 : Matrix Axis Axis ℝ).PosSemidef := PosSemidef.one
  have hp := ha.add_posSemidef
    (hI.smul (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hv hρ.le)))
  rw [sub_smul, ← add_sub_assoc, sub_add_cancel] at hp
  exact hp

end Vortex.Cutoff
end
