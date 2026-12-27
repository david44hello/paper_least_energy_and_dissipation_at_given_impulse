-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Circulation
public import Vortex.FreePeriods

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Rebase

set_option autoImplicit false

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Region}
    {P : Flow →ₗ[ℝ] (κ → ℝ)} {e : κ → Flow} {A : Matrix κ κ ℝ}

theorem exactPeriods (hex : D.ExactPeriods P) (hA : IsUnit A) :
    D.ExactPeriods ((Matrix.mulVecLin A).comp P) := by
  have hinj : Function.Injective (Matrix.mulVecLin A) :=
    Matrix.mulVec_injective_of_isUnit hA
  intro u
  rw [hex u, LinearMap.comp_apply, map_eq_zero_iff (Matrix.mulVecLin A) hinj]

theorem harmonic_basis
    (he : ∀ i, e i ∈ D.harmonic ∧ P (e i) = Pi.single i 1) (hA : IsUnit A) :
    ∀ i, Region.rebase e A i ∈ D.harmonic ∧
      ((Matrix.mulVecLin A).comp P) (Region.rebase e A i) = Pi.single i 1 := by
  let := hA.invertible
  intro i
  unfold Region.rebase
  refine ⟨synth_mem (fun k => (he k).1) _, ?_⟩
  have hi : A⁻¹ᵀ i = A⁻¹ *ᵥ Pi.single i 1 :=
    (Matrix.mulVec_single_one A⁻¹ i).symm
  rw [LinearMap.comp_apply, Matrix.mulVecLin_apply,
    Region.periods_synth (P := P) (e := e) (fun k => (he k).2),
    hi, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

theorem coupling_rebase {ι : Type*} (ρ : ℝ) (v : ι → Flow)
    (e : κ → Flow) (A : Matrix κ κ ℝ) :
    Region.coupling ρ v (Region.rebase e A) = Region.coupling ρ v e * A⁻¹ := by
  apply Matrix.ext_iff_mulVec.mpr
  intro a
  rw [← Region.coupling_action, Region.rebase_sum, Region.coupling_action,
    Matrix.mulVec_mulVec]

/-- Both contributions to the minimum energy in `Cutoff.theorem_two`
are unchanged when the period coordinates are transformed by `A`. -/
theorem theorem_two_terms (η : Cutoff D) (o : X) (ρ : ℝ)
    (e : κ → Flow) (hA : IsUnit A) (p : Six → ℝ) (a : κ → ℝ) :
    let C (g : κ → Flow) : Matrix Six κ ℝ :=
      of fun i j => η.impulse o ρ (g j) i
    let f := Region.rebase e A
    let b := A *ᵥ a
    ρ / 2 * (b ⬝ᵥ (gram ℝ f *ᵥ b)) = ρ / 2 * (a ⬝ᵥ (gram ℝ e *ᵥ a)) ∧
    form (η.virtual o ρ) (p - C f *ᵥ b) / 2 =
      form (η.virtual o ρ) (p - C e *ᵥ a) / 2 := by
  obtain ⟨_, _, hL, hC⟩ := Region.change_basis e A hA a ρ (η.tests o)
  simp only [Cutoff.impulse_eq]
  exact ⟨congrArg (fun x : ℝ => ρ / 2 * x) hL,
    congrArg (fun x : Six → ℝ => form (η.virtual o ρ) (p - x) / 2) hC⟩

/-- The effective mass is invariant under the simultaneous transformation
of the coupling and inductance matrices. -/
theorem effectiveMass_congr {ι : Type} (ρ : ℝ) (M : Matrix ι ι ℝ)
    (C : Matrix ι κ ℝ) (L : Matrix κ κ ℝ) (hA : IsUnit A) :
    FreePeriods.effectiveMass ρ M (C * A⁻¹) (A⁻¹ᵀ * L * A⁻¹) =
      FreePeriods.effectiveMass ρ M C L := by
  let := hA.invertible
  simp only [FreePeriods.effectiveMass, Matrix.transpose_mul, Matrix.mul_inv_rev,
    Matrix.inv_inv_of_invertible, Matrix.mul_assoc,
    Matrix.inv_mul_cancel_left_of_invertible]

theorem effectiveMass_rebase {ι : Type} (ρ : ℝ) (M : Matrix ι ι ℝ)
    (v : ι → Flow) (e : κ → Flow) (hA : IsUnit A) :
    FreePeriods.effectiveMass ρ M (Region.coupling ρ v (Region.rebase e A))
        (gram ℝ (Region.rebase e A)) =
      FreePeriods.effectiveMass ρ M (Region.coupling ρ v e) (gram ℝ e) := by
  rw [coupling_rebase, (Region.change_basis e A hA 0 ρ v).2.1]
  exact effectiveMass_congr ρ M _ _ hA

/-- An integral change of basis with an integral inverse supplies the
real unit and its inverse used in all the preceding identities. -/
theorem intCast_inverse {U V : Matrix κ κ ℤ} (hUV : U * V = 1) (hVU : V * U = 1) :
    IsUnit ((Int.castRingHom ℝ).mapMatrix U) ∧
      ((Int.castRingHom ℝ).mapMatrix U)⁻¹ = (Int.castRingHom ℝ).mapMatrix V := by
  let φ : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix
  change IsUnit (φ U) ∧ (φ U)⁻¹ = φ V
  have huv : φ U * φ V = 1 := by rw [← φ.map_mul, hUV, φ.map_one]
  have hvu : φ V * φ U = 1 := by rw [← φ.map_mul, hVU, φ.map_one]
  exact ⟨isUnit_iff_exists.mpr ⟨φ V, huv, hvu⟩, Matrix.inv_eq_right_inv huv⟩

theorem integral_basis (hex : D.ExactPeriods P)
    (he : ∀ i, e i ∈ D.harmonic ∧ P (e i) = Pi.single i 1)
    {U V : Matrix κ κ ℤ} (hUV : U * V = 1) (hVU : V * U = 1) :
    let A := (Int.castRingHom ℝ).mapMatrix U
    let B := (Int.castRingHom ℝ).mapMatrix V
    let P' := (Matrix.mulVecLin A).comp P
    D.ExactPeriods P' ∧
      ∀ i, synth e (Bᵀ i) ∈ D.harmonic ∧ P' (synth e (Bᵀ i)) = Pi.single i 1 := by
  obtain ⟨hA, hB⟩ := intCast_inverse hUV hVU
  refine ⟨exactPeriods hex hA, ?_⟩
  simpa only [Region.rebase, hB] using harmonic_basis he hA

end Vortex.Rebase
end
