-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.ACmeasure
public import Vortex.Radial
public import Vortex.GaussianTruncated

@[expose] public section
noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace Vortex.Gaussian

private def dipoleWeight (σ x r : ℝ) : ℝ :=
  (if r ≤ σ*x then 1 else (σ*x)^3/r^3) * Real.exp (-r^2/(2*σ^2))

private theorem dipole_radial {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x)
    (ht : IntegrableOn (fun r : ℝ => r * Real.exp (-r^2/(2*σ^2))) (Set.Ioi (σ*x))) :
    IntegrableOn (fun r : ℝ => r^4 * dipoleWeight σ x r) (Set.Ioi 0) ∧
    (∫ r in Set.Ioi (0:ℝ), r^4 * dipoleWeight σ x r) =
      σ^5 * ((∫ r in (0:ℝ)..x, r^4 * Real.exp (-r^2/2)) +
        x^3 * (∫ r in Set.Ioi x, r * Real.exp (-r^2/2))) := by
  let g := fun r : ℝ => Real.exp (-r^2/(2*σ^2))
  let F := fun r : ℝ => r^4 * dipoleWeight σ x r
  have hR := mul_pos hσ hx
  have ei : Set.EqOn F (fun r => r^4 * g r) (Set.Ioc 0 (σ*x)) := by
    intro r hr
    simp only [F, dipoleWeight, ite_eq_left hr.2, one_mul, g]
  have eo : Set.EqOn F (fun r => (σ*x)^3 * (r * g r)) (Set.Ioi (σ*x)) := by
    intro r hr
    have h : σ*x < r := hr
    have hp := hR.trans h
    simp only [F, dipoleWeight, ite_eq_right h.not_ge, g]
    field_simp [hp.ne']
  have hi : IntegrableOn F (Set.Ioc 0 (σ*x)) := by
    rw [integrableOn_congr_fun ei measurableSet_Ioc]
    have hc : Continuous (fun r : ℝ => r^4 * g r) := by
      unfold g
      fun_prop
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have ho : IntegrableOn F (Set.Ioi (σ*x)) := by
    rw [integrableOn_congr_fun eo measurableSet_Ioi]
    exact Integrable.const_mul ht ((σ*x)^3)
  have hd : Disjoint (Set.Ioc 0 (σ*x)) (Set.Ioi (σ*x)) :=
    Set.disjoint_left.mpr fun _ h k => h.2.not_gt k
  have hu : Set.Ioc 0 (σ*x) ∪ Set.Ioi (σ*x) = Set.Ioi 0 := by
    ext r
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    rcases le_or_gt r (σ*x) with h | h
    · simp [h, h.not_gt]
    · simp [h, hR.trans h]
  rw [← hu]
  constructor
  · exact hi.union ho
  rw [setIntegral_union hd measurableSet_Ioi hi ho,
    setIntegral_congr_fun measurableSet_Ioc ei,
    setIntegral_congr_fun measurableSet_Ioi eo,
    ← intervalIntegral.integral_of_le hR.le, integral_const_mul]
  have hg (r : ℝ) : g (σ*r) = Real.exp (-r^2/2) := by
    unfold g
    congr 1
    field_simp [hσ.ne']
  have h₁ : (∫ r in (0:ℝ)..x, (σ*r)^4 * g (σ*r)) =
      σ⁻¹ • ∫ r in (σ*0)..(σ*x), r^4 * g r :=
    intervalIntegral.integral_comp_mul_left (fun r : ℝ => r^4 * g r) hσ.ne'
  have h₂ := integral_comp_mul_left_Ioi (fun r : ℝ => r * g r) x hσ
  simp only [hg, mul_pow, mul_assoc, mul_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_const_mul] at h₁ h₂
  have cancel {a b : ℝ} (h : a = σ⁻¹ * b) : b = σ * a := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  rw [cancel h₁, cancel h₂]
  ring

/-- The centered Gaussian dipole supplies the impulse identity in
`truncated_energy_fraction` at radius `σ * x`. -/
theorem truncated_impulse {ρ σ c x : ℝ} {e : X} {w : Flow}
    (hσ : 0 < σ) (hx : 0 < x)
    (hw : Integrable (fun y => ‖w y‖) volume)
    (hrep : ⇑w =ᵐ[volume] fun y =>
      (c * Real.exp (-‖y‖^2/(2*σ^2))) • cross e y)
    (ht : IntegrableOn (fun r : ℝ => r * Real.exp (-r^2/(2*σ^2))) (Set.Ioi (σ*x))) :
    Truncated.eff ρ (σ*x) 0 (ACmeasure.polar w hw) =
      (4*π/3 * ρ * c * σ^5 *
        ((∫ r in (0:ℝ)..x, r^4 * Real.exp (-r^2/2)) +
          x^3 * (∫ r in Set.Ioi x, r * Real.exp (-r^2/2)))) • e := by
  obtain ⟨hi, hv⟩ := dipole_radial hσ hx ht
  have hm : Measurable (dipoleWeight σ x) := by
    unfold dipoleWeight
    apply Measurable.mul
    · exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const (by fun_prop)
    · fun_prop
  apply ext_inner_left ℝ
  intro b
  let φ := fun y : X => SphereTest.weight (σ*x) y • cross b y
  have hp : ⟪b, Truncated.eff ρ (σ*x) 0 (ACmeasure.polar w hw)⟫_ℝ =
      ρ/2 * MeasureCurl.pairing (ACmeasure.polar w hw) φ := by
    rw [Truncated.eff, real_inner_smul_right,
      ← integral_inner (Truncated.kernel_integrable (mul_pos hσ hx)
        (ACmeasure.finiteVariation hw 0)), MeasureCurl.pairing]
    simp only [φ, sub_zero, real_inner_smul_right, Wake.cross_pair,
      real_inner_smul_left]
  have hf : (∫ y, ⟪w y, φ y⟫_ℝ) =
      c * ∫ y : X, ⟪Radial.V e y, Radial.V b y⟫_ℝ * dipoleWeight σ x ‖y‖ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hrep] with y hy
    simp only [hy, φ, real_inner_smul_left, real_inner_smul_right,
      SphereTest.weight, dipoleWeight, cross, Radial.V]
    ring
  rw [hp, ACmeasure.pairing_polar, hf,
    Radial.integral_inner_V_mul_radial hm hi e b, hv,
    real_inner_smul_right, real_inner_comm]
  ring

end Vortex.Gaussian
end
