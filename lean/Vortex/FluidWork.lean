-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.RigidBody
public import Vortex.LocalExact
public import Vortex.WorkMeasurable
public import Vortex.Work
public import Vortex.WeakCurl

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter

namespace Vortex.RigidBody

open Stroke MeasureCurl Truncated Wake TimeBound

variable {τ ρ μ p R W : ℝ} {o : X} {u : Flow}
  {B : ℝ → Set X} {G : ℝ → Strain.DerivTensor} {w : ℝ → Flow}

theorem Extension.rate_eq (h : Extension τ B G w u) (μ : ℝ) :
    ∀ᵐ t ∂timeMeasure τ, rate μ B G t = dissipation μ (w t) := by
  filter_upwards [h.gradient] with t ht
  obtain ⟨ha,V,Ω,x,hg⟩ := ht
  exact fluidStrain_eq_dissipation μ (h.body t) hg ha

theorem Extension.input_eq (h : Extension τ B G w u) (ρ μ : ℝ) :
    input ρ μ τ B G u = kinetic ρ u + ∫ t in Set.Icc (0:ℝ) τ, rate μ B G t := by
  rw [input, fluidEnergy_eq_kinetic ρ (h.body τ) h.rest]

/-- Support-free work bound for a rigid extension, including its terminal cost. -/
theorem support_free {m : Polar}
    (_hτ : 0 ≤ τ) (h : Extension τ B G w u) (hρ : 0 < ρ) (hμ : 0 < μ) (hp : 5/2 < p) (hr : 0 < R)
    (hd : CompactDensity) (hs : ScalarDensity)
    (hu : u ∈ sol) (hc : IsCurl m u) (ht : finiteVariation m o)
    (hw : TimeMeasurable w τ)
    (hm : ∀ᵐ t ∂timeMeasure τ, Integrable (momentDensity p o (w t)))
    (hφ : IntegrableOn (rate μ B G) (Set.Icc (0:ℝ) τ))
    (hW : input ρ μ τ B G u ≤ W) :
    let D := fun t => Dp p (cpSq p) ρ ‖globalImpulse ρ o (w t)‖ (moment p o (w t))
    let lower := ‖eff ρ R o m‖^2 / (4*π*ρ*R^3) + μ * ∫ t in Set.Icc (0:ℝ) τ, D t
    IntegrableOn D (Set.Icc (0:ℝ) τ) ∧ lower ≤ input ρ μ τ B G u ∧ lower ≤ W := by
  obtain ⟨hM,hI⟩ := Work.wake_measurable (w := w) (τ := τ) hw hp hm ρ
  dsimp only
  rw [h.input_eq] at hW ⊢
  exact Work.support_free hd hs hu hc ht hp hr hρ hμ hφ (h.rate_eq μ) hm hI hM hW

/-- The confined work bound needs support at terminal time separately. -/
theorem confined_work {D : Region} {E : ℝ → Region} {v : ℝ → Flow}
    (_hτ : 0 ≤ τ) (h : Extension τ B G w u) (hρ : 0 < ρ) (hμ : 0 < μ)
    (η : Cutoff D) (hex : D.ExteriorExact) (hd : D.ExteriorDensity)
    (hu : u ∈ admissible D.set) (ζ : ∀ t, Cutoff (E t))
    (hdata : ∀ᵐ t ∂timeMeasure τ, (E t).Inversion ∧
      HasVorticity (v t) (w t) ∧ v t ∈ admissible (E t).set ∧ volume (frontier (E t).set) = 0)
    (hφ : IntegrableOn (rate μ B G) (Set.Icc (0:ℝ) τ))
    (hQ : AEMeasurable (fun t => form ((ζ t).inertia o)
      ((ζ t).impulse o ρ (v t) ∘ Sum.inl)) (timeMeasure τ))
    (hW : input ρ μ τ B G u ≤ W) :
    let Q := fun t => form ((ζ t).inertia o) ((ζ t).impulse o ρ (v t) ∘ Sum.inl)
    let lower := terminalFloor η o ρ u + (4*μ/ρ^2) * ∫ t in Set.Icc (0:ℝ) τ, Q t
    IntegrableOn Q (Set.Icc (0:ℝ) τ) ∧ lower ≤ input ρ μ τ B G u ∧ lower ≤ W := by
  dsimp only
  rw [h.input_eq] at hW ⊢
  refine confined_stroke (w := w) (I := fun t => (ζ t).impulse o ρ (v t) ∘ Sum.inl)
    η (Region.no_periods hex hd) o hρ hμ hu ζ hφ hQ ?_ hW
  filter_upwards [hdata, h.rate_eq μ] with t ht hz
  have hin := ht.2.1.mem_inside_of_admissible (D := E t) ht.2.2.1 ht.2.2.2
  exact ⟨(E t).local_exact,ht.1,hin,(ζ t).linear_part ht.2.1 hin o ρ,hz⟩

end Vortex.RigidBody
end
