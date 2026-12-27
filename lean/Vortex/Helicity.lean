-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Fields
public import Vortex.Schur

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Helicity

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

theorem form_nonneg (hA : A.PosDef) (x : ι → ℝ) : 0 ≤ form A x := by
  simpa only [form, star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg x

theorem form_pos (hA : A.PosDef) {x : ι → ℝ} (hx : x ≠ 0) : 0 < form A x := by
  simpa only [form, star_trivial] using hA.inv.dotProduct_mulVec_pos hx

variable {ρ μ : ℝ} {u w : Flow}
    {M : Matrix Six Six ℝ} {J B D : Matrix Axis Axis ℝ}

theorem helicity_bound (hρ : 0 < ρ) (hμ : 0 < μ) (u w : Flow) :
    ρ * μ / 2 * |helicity u w| ^ 2 ≤ kinetic ρ u * dissipation μ w := by
  have hcs : |helicity u w| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
  calc
    _ ≤ ρ * μ / 2 * (‖u‖ * ‖w‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcs 2) (by positivity)
    _ = _ := by
      unfold kinetic dissipation enstrophy
      ring

theorem tradeoff_of_bounds {E F : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hu : E ≤ kinetic ρ u) (hw : F ≤ dissipation μ w) :
    max (E * F) (ρ * μ / 2 * |helicity u w| ^ 2) ≤
      kinetic ρ u * dissipation μ w :=
  max_le (mul_le_mul hu hw hF (hE.trans hu)) (helicity_bound hρ hμ u w)

theorem tradeoff_of_energy {E : ℝ} {I : Axis → ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hJ : J.PosDef)
    (hE : 0 ≤ E) (hu : E ≤ kinetic ρ u)
    (hw : 4 * μ / ρ ^ 2 * form J I ≤ dissipation μ w) :
    max (4 * μ / ρ ^ 2 * E * form J I) (ρ * μ / 2 * |helicity u w| ^ 2) ≤
      kinetic ρ u * dissipation μ w := by
  have hF : 0 ≤ 4 * μ / ρ ^ 2 * form J I :=
    mul_nonneg (by positivity) (form_nonneg hJ I)
  rw [show 4 * μ / ρ ^ 2 * E * form J I =
    E * (4 * μ / ρ ^ 2 * form J I) by ring]
  exact tradeoff_of_bounds hρ hμ hE hF hu hw

theorem joint_tradeoff {I L : Axis → ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hM : M.PosDef) (hJ : J.PosDef)
    (hu : form M (Sum.elim I L) / 2 ≤ kinetic ρ u)
    (hw : 4 * μ / ρ ^ 2 * form J I ≤ dissipation μ w) :
    let p := Sum.elim I L
    max (2 * μ / ρ ^ 2 * form M p * form J I) (ρ * μ / 2 * |helicity u w| ^ 2) ≤
      kinetic ρ u * dissipation μ w := by
  intro p
  have hE : 0 ≤ form M p / 2 := div_nonneg (form_nonneg hM p) (by positivity)
  rw [show 2 * μ / ρ ^ 2 * form M p * form J I =
    4 * μ / ρ ^ 2 * (form M p / 2) * form J I by ring]
  exact tradeoff_of_energy hρ hμ hJ hE hu hw

theorem impulse_ne_zero_of_residual {I L : Axis → ℝ}
    (hr : (3 / ρ) • L ≠ Bᵀ *ᵥ (J⁻¹ *ᵥ ((2 / ρ) • I))) :
    Sum.elim I L ≠ 0 := by
  intro h
  have hI : I = 0 := funext fun i => congrFun h (Sum.inl i)
  have hL : L = 0 := funext fun i => congrFun h (Sum.inr i)
  apply hr
  simp only [hI, hL, smul_zero, Matrix.mulVec_zero]

theorem coupled_vs_linear (hρ : 0 < ρ) (hμ : 0 < μ) (hM : M.PosDef)
    (hG : (fromBlocks J B Bᵀ D).PosDef) (I L : Axis → ℝ) :
    let G := fromBlocks J B Bᵀ D
    let p := Sum.elim I L
    let q := Sum.elim ((2 / ρ) • I) ((3 / ρ) • L)
    2 * μ / ρ ^ 2 * form M p * form J I ≤ μ / 2 * form M p * form G q ∧
      (2 * μ / ρ ^ 2 * form M p * form J I < μ / 2 * form M p * form G q ↔
        (3 / ρ) • L ≠ Bᵀ *ᵥ (J⁻¹ *ᵥ ((2 / ρ) • I))) := by
  intro G p q
  have hs : form J ((2 / ρ) • I) ≤ form G q ∧
      (form J ((2 / ρ) • I) < form G q ↔
        (3 / ρ) • L - Bᵀ *ᵥ (J⁻¹ *ᵥ ((2 / ρ) • I)) ≠ 0) :=
    (schur_penalty J B D hG ((2 / ρ) • I) ((3 / ρ) • L)).2.2.2
  rw [sub_ne_zero] at hs
  have hscale : 2 * μ / ρ ^ 2 * form M p * form J I =
      μ / 2 * form M p * form J ((2 / ρ) • I) := by
    rw [form_smul]
    field_simp [hρ.ne']
  rw [hscale]
  have hc : 0 ≤ μ / 2 * form M p :=
    mul_nonneg (by positivity) (form_nonneg hM p)
  refine ⟨mul_le_mul_of_nonneg_left hs.1 hc, ?_⟩
  constructor
  · intro h
    exact hs.2.mp (lt_of_mul_lt_mul_left h hc)
  · intro hr
    have hp : p ≠ 0 := impulse_ne_zero_of_residual hr
    exact mul_lt_mul_of_pos_left (hs.2.mpr hr) (mul_pos (by positivity) (form_pos hM hp))

end Vortex.Helicity
end
