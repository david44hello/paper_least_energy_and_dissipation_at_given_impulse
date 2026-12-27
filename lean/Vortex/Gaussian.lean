-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.GaussianMoments
public import Vortex.GaussianFirst
public import Vortex.GaussianTruncated
public import Vortex.GaussianPeak
public import Vortex.GaussianDipole
public import Vortex.Realization

@[expose] public section
noncomputable section
open MeasureTheory Real Filter

namespace Vortex.Gaussian
open Wake

/-- The centered Gaussian fraction depends only on p for nonzero amplitude,
a unit direction and positive density and length scale. -/
theorem fraction {ρ c σ p : ℝ} {e : X} {w : Flow}
    (hp : 5/2 < p) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hc : c ≠ 0) (he : ‖e‖ = 1) (hw : ⇑w =ᵐ[volume] f c σ e) :
    Integrable (momentDensity p 0 w) ∧
    ‖globalImpulse ρ 0 w‖^2 / sharp p ρ (enstrophy w) (moment p 0 w) =
      12 / Real.sqrt π * sin (5*π/(2*p)) * (2*p-5)^(1-5/(2*p)) *
        (5 / momentFactor p)^(5/(2*p)) := by
  have hp' : -(5/2) < p := by linarith
  exact ⟨(moment_formula gaussian_integral hσ hp' hw).1,
    partA_ratio_explicit hp hσ hρ hc he (impulse_eq gaussian_integral hσ hw ρ)
      (enstrophy_eq gaussian_integral hσ he hw) (moment_eq gaussian_integral hσ hp' hw)⟩

theorem peak_value {x : ℝ} (hx : 0 < x)
    (he : 2*x^3 * Real.exp (-x^2/2) = 3 * J x) :
    captured x = 16/(3*Real.sqrt π) * x^3 * Real.exp (-x^2) := by
  have hj : J x = 2*x^3 * Real.exp (-x^2/2) / 3 := by linarith
  rw [captured,hj, div_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,add_halves]
  field_simp
  ring

/-- For the centered dipole with nonzero amplitude, given its Fourier
energy, the optimizing dimensionless radius works at every positive scale. -/
theorem energy_share {ρ c σ x : ℝ} {e : X} {w u : Flow}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hc : c ≠ 0) (hx : 0 < x) (he : ‖e‖ = 1)
    (hw : ⇑w =ᵐ[volume] f c σ e)
    (hE : kinetic ρ u = π^(3/2 : ℝ) / 3 * ρ * c^2 * σ^7) :
    ∃ hi : Integrable (fun y => ‖w y‖) volume,
      ‖Truncated.eff ρ (σ*x) 0 (ACmeasure.polar w hi)‖^2 /
        (4*π*ρ*(σ*x)^3) / kinetic ρ u = captured x := by
  have hi := (Wake.first_moment (absolute gaussian_integral hσ hw)).1
  have ht : IntegrableOn (fun r : ℝ => r * Real.exp (-r^2/(2*σ^2))) (Set.Ioi (σ*x)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq
      (show 0 < (2*σ^2)⁻¹ by positivity) (show (-1:ℝ) < 1 by norm_num)
    apply (h.mono_set (Set.Ioi_subset_Ioi (mul_pos hσ hx).le)).congr_fun _ measurableSet_Ioi
    intro r _
    dsimp only
    rw [Real.rpow_one, show -(2*σ^2)⁻¹ * r^2 = -r^2 / (2*σ^2) by ring]
  exact ⟨hi,truncated_energy_fraction hρ hσ hc hx he
    (truncated_impulse (c := c) (e := e) hσ hx hi hw ht) hE⟩

end Vortex.Gaussian
end
