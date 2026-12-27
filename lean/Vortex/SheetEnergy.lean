-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Truncated

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open MeasureCurl
namespace Truncated

variable {o : X} {R ρ : ℝ} {u : Flow}

theorem kinetic_nonneg (hρ : 0 < ρ) (v : Flow) : 0 ≤ kinetic ρ v := by
  unfold kinetic
  positivity

theorem kinetic_zero (hρ : 0 < ρ) (v : Flow) : kinetic ρ v = 0 ↔ v = 0 := by
  simp [kinetic, hρ.ne']

theorem directional_gap (hd : CompactDensity) (hs : ScalarDensity)
    (hρ : 0 < ρ) (hR : 0 < R) (hu : u ∈ sol) (o b : X) (hb : ‖b‖ = 1) :
    let t := ⟪b,meanImpulse ρ R o u⟫_ℝ
    kinetic ρ u = t^2/(4*π*ρ*R^3) +
      kinetic ρ (u - (t/(2*π*ρ*R^3)) • field hR o b) := by
  dsimp only
  rw [volume_duality hs hR o hu]
  unfold kinetic
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, norm_sq hd hs hR, hb]
  field_simp
  ring

theorem along (hd : CompactDensity) (hs : ScalarDensity)
    (hρ : 0 < ρ) (hR : 0 < R) (hu : u ∈ sol) (o b : X) (hb : ‖b‖ = 1) :
    let t := ⟪b,meanImpulse ρ R o u⟫_ℝ
    t^2 / (4*π*ρ*R^3) ≤ kinetic ρ u ∧
      (kinetic ρ u = t^2/(4*π*ρ*R^3) ↔
        u = (t/(2*π*ρ*R^3)) • field hR o b) := by
  have he := directional_gap hd hs hρ hR hu o b hb
  dsimp only at he ⊢
  rw [he]
  exact ⟨le_add_of_nonneg_right (kinetic_nonneg hρ _), by simp [kinetic_zero hρ, sub_eq_zero]⟩

theorem ball_mean (hd : CompactDensity) (hs : ScalarDensity)
    (hρ : 0 < ρ) (hR : 0 < R) (hu : u ∈ sol) (o : X) :
    let p := meanImpulse ρ R o u
    ‖p‖^2 / (4*π*ρ*R^3) ≤ kinetic ρ u ∧
    (p = 0 → (kinetic ρ u = ‖p‖^2 / (4*π*ρ*R^3) ↔ u = 0)) ∧
    (p ≠ 0 → (kinetic ρ u = ‖p‖^2 / (4*π*ρ*R^3) ↔
      ∃ c : ℝ, 0 < c ∧ u = c • field hR o (‖p‖⁻¹ • p))) := by
  intro p
  by_cases hp : p = 0
  · simp [hp, kinetic_nonneg hρ, kinetic_zero hρ]
  have hn := norm_pos_iff.mpr hp
  let b := ‖p‖⁻¹ • p
  have hb : ‖b‖ = 1 := by
    unfold b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have ha : ⟪b,p⟫_ℝ = ‖p‖ := by
    unfold b
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h := along hd hs hρ hR hu o b hb
  change ⟪b, p⟫_ℝ^2 / _ ≤ _ ∧ (kinetic ρ u = ⟪b,p⟫_ℝ^2 / _ ↔
    u = (⟪b,p⟫_ℝ / _) • _) at h
  rw [ha] at h
  refine ⟨h.1, fun h0 => (hp h0).elim, fun _ => h.2.trans ⟨fun he => ⟨_, by positivity, he⟩, ?_⟩⟩
  rintro ⟨c,_,hc⟩
  have hi : ‖p‖ = ρ * ⟪u, field hR o b⟫_ℝ :=
    ha.symm.trans (volume_duality hs hR o hu ρ b)
  change u = c • field hR o b at hc
  rw [hc, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sq hd hs hR, hb] at hi
  rw [hc, hi]
  congr 1
  field_simp

/-- Theorem 5(2). Both the volume formula and the equality cases, under
the indicated classical density results. -/
theorem global_energy (hd : CompactDensity) (hs : ScalarDensity)
    (hρ : 0 < ρ) (hR : 0 < R) {m : Polar} (hm : finiteVariation m o)
    (hu : IsCurl m u) (hsol : u ∈ sol) :
    let p := eff ρ R o m
    p = (3*ρ/2) • (∫ x in Metric.ball o R, u x) ∧
    ‖p‖^2/(4*π*ρ*R^3) ≤ kinetic ρ u ∧
    (p = 0 → (kinetic ρ u = ‖p‖^2/(4*π*ρ*R^3) ↔ u = 0)) ∧
    (p ≠ 0 → (kinetic ρ u = ‖p‖^2/(4*π*ρ*R^3) ↔
      ∃ c : ℝ, 0 < c ∧ u = c • field hR o (‖p‖⁻¹ • p))) := by
  rw [effective_eq hd hs hR hm hu hsol]
  exact ⟨rfl,ball_mean hd hs hρ hR hsol o⟩

end Truncated

end Vortex
end
