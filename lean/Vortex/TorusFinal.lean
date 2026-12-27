-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Torus
public import Vortex.TorusRemainder
public import Vortex.BodyMass

@[expose] public section
noncomputable section

open Asymptotics Filter Real
open scoped Topology

namespace Vortex.Torus

variable {D : ℝ → Region} (η : ∀ a, Cutoff (D a)) (e : ℝ → Fin 1 → Flow)

def I (ρ : ℝ) (u : ℝ → Flow) (a : ℝ) : ℝ :=
  (η a).impulse 0 ρ (u a) (.inl 2)

def I₁ (ρ a : ℝ) : ℝ :=
  (η a).impulse 0 ρ (e a 0) (.inl 2)

def axialMass (ρ a : ℝ) : ℝ :=
  ρ * ‖(D a).lift ((η a).tests 0 (.inl 2))‖ ^ 2

def L (a : ℝ) : ℝ :=
  ‖e a 0‖ ^ 2

def residual (ρ Γ : ℝ) (u : ℝ → Flow) (a : ℝ) : ℝ :=
  (I η ρ u a - Γ * I₁ η e ρ a) ^ 2 / (2 * axialMass η ρ a)

def energyBound (ρ Γ : ℝ) (u : ℝ → Flow) (a : ℝ) : ℝ :=
  ρ * Γ ^ 2 / 2 * L e a + residual η e ρ Γ u a

def uniformRing (ρ R Γ a : ℝ) : ℝ :=
  ρ * Γ ^ 2 * R / 2 * (log (8 * R / a) - 7 / 4)

/-- Corollary 2 for a family of competitors at fixed circulation.
The displaced fluid mass suffices to control the impulse penalty. -/
theorem thin_torus {ρ R Γ : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (P : ℝ → (Flow →ₗ[ℝ] (Fin 1 → ℝ))) (u : ℝ → Flow)
    (hD : ∀ᶠ a in 𝓝[>] (0 : ℝ), (D a).set = TorusGeometry.torus R a)
    (hc : ∀ᶠ a in 𝓝[>] (0 : ℝ), TorusGeometry.ToroidalChange R a)
    (hex : ∀ᶠ a in 𝓝[>] (0 : ℝ), (D a).ExactPeriods (P a))
    (he : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ j, e a j ∈ (D a).harmonic ∧ P a (e a j) = Pi.single j 1)
    (hu : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      u a ∈ admissible (D a).set ∧ P a (u a) 0 = Γ)
    (hL : (fun a => L e a - R * (log (8 * R / a) - 2)) =O[𝓝[>] (0 : ℝ)]
      (fun a => (a / R) ^ 2 * log (R / a) ^ 2))
    (hI : (fun a => I η ρ u a - Γ * I₁ η e ρ a) =O[𝓝[>] (0 : ℝ)]
      (fun a => ρ * Γ * a ^ 2 * log (R / a))) :
    (∀ᶠ a in 𝓝[>] (0 : ℝ), energyBound η e ρ Γ u a ≤ kinetic ρ (u a)) ∧
    (residual η e ρ Γ u =O[𝓝[>] (0 : ℝ)]
      (fun a => ρ * Γ ^ 2 / R * (a ^ 2 * log (R / a) ^ 2))) ∧
    Tendsto (residual η e ρ Γ u) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun a => uniformRing ρ R Γ a - energyBound η e ρ Γ u a)
      (𝓝[>] (0 : ℝ)) (𝓝 (ρ * Γ ^ 2 * R / 8)) ∧
    (Γ ≠ 0 → ∀ᶠ a in 𝓝[>] (0 : ℝ),
      energyBound η e ρ Γ u a < uniformRing ρ R Γ a) := by
  have hM : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      2 * π ^ 2 * ρ * R * a ^ 2 ≤ axialMass η ρ a := by
    filter_upwards [hD, hc] with a hd ht
    rw [show 2 * π ^ 2 * ρ * R * a ^ 2 = ρ * (2 * π ^ 2 * R * a ^ 2) by ring]
    exact (TorusGeometry.axial_mass_lower (η a) 0 hd ht hρ.le).trans_eq
      (axial_mass_eq (η a) 0 ρ)
  constructor
  · filter_upwards [hex, he, hu] with a hx hj hv
    have hb := (axial_bound hx hj (η a) 0 hρ hv.1).1
    rw [hv.2, div_mul_eq_mul_div] at hb
    exact hb
  constructor
  · apply isBigO_iff.mpr
    by_cases hΓ : Γ = 0
    · obtain ⟨c, hc'⟩ := isBigO_iff.mp hI
      use 1
      filter_upwards [hc'] with a ha
      simp only [hΓ, mul_zero, zero_mul, sub_zero, norm_zero] at ha
      have hi := norm_eq_zero.mp (ha.antisymm (norm_nonneg (I η ρ u a)))
      simp [residual, hΓ, hi]
    · obtain ⟨c, hc'⟩ := isBigO_iff.mp (thin_residual_isBigO hρ hR hM hI)
      have hk : ρ * Γ ^ 2 / R ≠ 0 :=
        div_ne_zero (mul_ne_zero hρ.ne' (pow_ne_zero 2 hΓ)) hR.ne'
      use c / ‖ρ * Γ ^ 2 / R‖
      filter_upwards [hc'] with a ha
      rw [norm_mul (ρ * Γ ^ 2 / R), ← mul_assoc,
        div_mul_cancel₀ c (norm_ne_zero_iff.mpr hk)]
      exact ha
  exact ⟨thin_residual_tendsto hρ hR hM hI,
    thin_gap_tendsto hρ hR hM hI hL,
    thin_gap_eventually_strict hρ hR hM hI hL⟩

end Vortex.Torus
end
