-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.SheetEnergy
public import Vortex.WakeLaw
public import Vortex.TimeBound

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

namespace Work
open Stroke MeasureCurl Truncated Wake

variable {τ p μ ρ R W : ℝ} {o : X} {m : Polar} {u : Flow}
  {w : ℝ → Flow} {φ : ℝ → ℝ}

/-- The support-free stroke floor uses the terminal measure only at the
terminal time and the weighted enstrophy hypothesis almost everywhere in time. -/
theorem support_free (hd : CompactDensity) (hs : ScalarDensity)
    (hu : u ∈ sol) (hc : IsCurl m u) (ht : finiteVariation m o)
    (hp : 5/2 < p) (hr : 0 < R) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hφ : IntegrableOn φ (Set.Icc (0 : ℝ) τ))
    (hZ : ∀ᵐ t ∂timeMeasure τ, φ t = dissipation μ (w t))
    (hw : ∀ᵐ t ∂timeMeasure τ, Integrable (momentDensity p o (w t)))
    (hI : AEMeasurable (fun t => ‖globalImpulse ρ o (w t)‖) (timeMeasure τ))
    (hM : AEMeasurable (fun t => moment p o (w t)) (timeMeasure τ))
    (hW : kinetic ρ u + (∫ t in Set.Icc (0:ℝ) τ, φ t) ≤ W) :
    let D := fun t => Dp p (cpSq p) ρ ‖globalImpulse ρ o (w t)‖ (moment p o (w t))
    let lower := ‖eff ρ R o m‖^2 / (4*π*ρ*R^3) + μ * ∫ t in Set.Icc (0:ℝ) τ, D t
    IntegrableOn D (Set.Icc (0:ℝ) τ) ∧
    lower ≤ kinetic ρ u + (∫ t in Set.Icc (0:ℝ) τ, φ t) ∧ lower ≤ W := by
  let D := fun t => Dp p (cpSq p) ρ ‖globalImpulse ρ o (w t)‖ (moment p o (w t))
  have hD : AEMeasurable D (timeMeasure τ) :=
    (measurable_Dp p (cpSq p) ρ).comp_aemeasurable (hI.prodMk hM)
  have hrate : ∀ᵐ t ∂timeMeasure τ, μ * D t ≤ φ t := by
    filter_upwards [hZ,hw] with t hz hi
    exact (rate hp hi hρ hμ).trans_eq hz.symm
  obtain ⟨hint, hbound⟩ := integrate_floor hμ hφ.integrable hD
    (ae_of_all _ fun _ => Dp_nonneg (cpSq_pos hp) hρ) hrate
  have hE := (global_energy hd hs hρ hr ht hc hu).2.1
  have hl := add_le_add hE hbound
  exact ⟨hint,hl,hl.trans hW⟩

end Work

end Vortex
end
