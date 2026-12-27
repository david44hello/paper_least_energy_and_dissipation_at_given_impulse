-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Global

@[expose] public section
noncomputable section

namespace Vortex.Gaussian

open Real Wake

variable {p σ ρ c : ℝ} {o e : X} {w : Flow}

/-- The squared impulse fraction in Remark 3 with normalized moment `m`. -/
theorem partA_ratio {m : ℝ} (hp : 5/2 < p) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hc : c ≠ 0) (hm : 0 < m) (he : ‖e‖ = 1)
    (hI : globalImpulse ρ o w = ((2 * π) ^ (3/2 : ℝ) * ρ * c * σ^5) • e)
    (hZ : enstrophy w = π ^ (3/2 : ℝ) * c^2 * σ^5)
    (hM : moment p o w = enstrophy w * σ^(2*p) * m) :
    ‖globalImpulse ρ o w‖^2 / sharp p ρ (enstrophy w) (moment p o w) =
      8 * π ^ (3/2 : ℝ) / (cpSq p * m^(5/(2*p))) := by
  have hp₂ : 2 * p ≠ 0 := by linarith only [hp]
  have hz : 0 < enstrophy w := by
    rw [hZ]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos pi_pos (3/2))
      (sq_pos_of_ne_zero hc)) (pow_pos hσ 5)
  have hs := Real.rpow_pos_of_pos hσ (2*p)
  have hscale : (σ^(2*p))^(5/(2*p)) = σ^5 := by
    rw [← Real.rpow_mul hσ.le, mul_div_cancel₀ 5 hp₂,
      ← Real.rpow_natCast, Nat.cast_ofNat]
  have hprod : enstrophy w ^ ((2*p-5)/(2*p)) * moment p o w ^ (5/(2*p)) =
      enstrophy w * σ^5 * m^(5/(2*p)) := by
    rw [hM, Real.mul_rpow (mul_pos hz hs).le hm.le, Real.mul_rpow hz.le hs.le,
      hscale, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hz, ← add_div,
      sub_add_cancel, div_self hp₂, Real.rpow_one]
  have htwo : ((2 : ℝ) ^ (3/2 : ℝ)) ^ 2 = 8 := by
    rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (3/2 : ℝ) + 3/2 = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hcp := cpSq_pos hp
  rw [sharp, mul_assoc (cpSq p * ρ^2), hprod, div_eq_div_iff]
  · rw [hI, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, hZ,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) pi_pos.le]
    simp only [mul_pow, htwo]
    ring
  · positivity
  · positivity

def momentFactor (p : ℝ) : ℝ :=
  Real.Gamma (p + 5/2) / Real.Gamma (5/2)

theorem momentFactor_pos (hp : 5/2 < p) : 0 < momentFactor p := by
  unfold momentFactor
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by norm_num))

/-- The Gaussian fraction with the sharp constant evaluated explicitly. -/
theorem partA_ratio_explicit (hp : 5/2 < p) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hc : c ≠ 0) (he : ‖e‖ = 1)
    (hI : globalImpulse ρ o w = ((2 * π) ^ (3/2 : ℝ) * ρ * c * σ^5) • e)
    (hZ : enstrophy w = π ^ (3/2 : ℝ) * c^2 * σ^5)
    (hM : moment p o w = enstrophy w * σ^(2*p) * momentFactor p) :
    ‖globalImpulse ρ o w‖^2 / sharp p ρ (enstrophy w) (moment p o w) =
      12 / Real.sqrt π * sin (5*π/(2*p)) * (2*p-5)^(1-5/(2*p)) *
        (5 / momentFactor p)^(5/(2*p)) := by
  have hm := momentFactor_pos hp
  have hπ : π ^ (3/2 : ℝ) * Real.sqrt π = π^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add pi_pos,
      show (3/2 : ℝ) + 1/2 = 2 by norm_num, Real.rpow_two]
  rw [partA_ratio hp hσ hρ hc hm he hI hZ hM, cpSq,
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 5) hm.le,
    div_mul_eq_div_div, div_div_eq_mul_div, ← hπ]
  field_simp
  ring

end Vortex.Gaussian
end
