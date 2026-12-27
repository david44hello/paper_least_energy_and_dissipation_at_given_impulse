-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Joint
public import Vortex.Stroke
public import Vortex.Solenoidal

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.TimeBound

set_option autoImplicit false

variable {D : Region}

variable {ρ : ℝ} {u : Flow}

/-- Restricting the six-component minimizer to the three translational
moment constraints gives the terminal kinetic energy bound. -/
theorem terminal_bound (η : Cutoff D) (hex : D.NoPeriods) (o : X)
    (hρ : 0 < ρ) (hu : u ∈ admissible D.set) :
    terminalFloor η o ρ u ≤ kinetic ρ u := by
  let p := η.impulse o ρ u
  obtain ⟨_, hpot, _, hp, he, hmin, _⟩ :=
    η.theorem_one Solenoidal.div_curl hex o hρ p
  let v : Axis → Flow := fun i => η.tests o (.inl i)
  have hi : LinearIndependent ℝ (D.kirchhoff v) :=
    (D.lift_independent (η.test_agrees o)).comp
      (Sum.inl : Axis → Six) Sum.inl_injective
  obtain ⟨_, _, _, _, htrans⟩ := D.energy_law (v := v) hρ
    (fun i => η.test_sol Solenoidal.div_curl o (.inl i)) hi (p ∘ Sum.inl)
  have hp' := (η.impulse_eq o ρ _).symm.trans hp
  have ht := (htrans _ hpot (funext fun i => congrFun hp' (.inl i))).1
  exact (ht.trans_eq he).trans (hmin u hu rfl).1

section Confined

variable {τ μ W : ℝ} {E : ℝ → Region} {w : ℝ → Flow}
    {I : ℝ → Axis → ℝ} {φ : ℝ → ℝ}
    (η : Cutoff D) (hex : D.NoPeriods) (o : X)
    (hρ : 0 < ρ) (hμ : 0 < μ) (hu : u ∈ admissible D.set)
    (ζ : ∀ t, Cutoff (E t))
    (hφ : IntegrableOn φ (Set.Icc (0 : ℝ) τ))
    (hQ : AEMeasurable (fun t => form ((ζ t).inertia o) (I t))
      (Stroke.timeMeasure τ))
    (hdata : ∀ᵐ t ∂Stroke.timeMeasure τ,
      (E t).LocalExact ∧ (E t).Inversion ∧ w t ∈ (E t).inside ∧
      I t = Region.linearImpulse ρ ((ζ t).rotations o) (w t) ∧
      φ t = dissipation μ (w t))

include hex hρ hμ hu hφ hQ hdata

/-- Theorem 3(4)(ii). The confined quadratic cost is integrable, and
the terminal and integrated viscous floors bound both the fluid input
work and the mechanical work. -/
theorem confined_stroke
    (hW : kinetic ρ u + (∫ t in Set.Icc (0 : ℝ) τ, φ t) ≤ W) :
    let Q := fun t => form ((ζ t).inertia o) (I t)
    let lower := terminalFloor η o ρ u +
      (4 * μ / ρ ^ 2) * (∫ t in Set.Icc (0 : ℝ) τ, Q t)
    IntegrableOn Q (Set.Icc (0 : ℝ) τ) ∧
    lower ≤ kinetic ρ u + (∫ t in Set.Icc (0 : ℝ) τ, φ t) ∧
    lower ≤ W := by
  let Q := fun t => form ((ζ t).inertia o) (I t)
  have h : ∀ᵐ t ∂Stroke.timeMeasure τ,
      0 ≤ Q t ∧ (4 * μ / ρ ^ 2) * Q t ≤ φ t := by
    filter_upwards [hdata] with t ht
    obtain ⟨hd, hb, hw, hI, he⟩ := ht
    have hs := (ζ t).stokes_zhukovskii o hd hb hρ hμ (I t)
    exact ⟨Helicity.form_nonneg hs.1 (I t),
      (hs.2.2.2.2.2 (w t) hw hI.symm).1.trans_eq he.symm⟩
  obtain ⟨hQ0, hbound⟩ := eventually_and.mp h
  exact ⟨(Stroke.confined_integral hρ hμ hφ hQ hQ0 hbound).1,
    Stroke.confined_stroke hρ hμ hφ hQ hQ0 hbound
      (terminal_bound η hex o hρ hu) hW⟩

/-- For a smooth solution the mechanical work equals the fluid input work. -/
theorem confined_stroke_smooth
    (hW : kinetic ρ u + (∫ t in Set.Icc (0 : ℝ) τ, φ t) = W) :
    let Q := fun t => form ((ζ t).inertia o) (I t)
    IntegrableOn Q (Set.Icc (0 : ℝ) τ) ∧
    terminalFloor η o ρ u +
      (4 * μ / ρ ^ 2) * (∫ t in Set.Icc (0 : ℝ) τ, Q t) ≤ W := by
  have h := confined_stroke η hex o hρ hμ hu ζ hφ hQ hdata hW.le
  exact ⟨h.1, h.2.2⟩

end Confined

end Vortex.TimeBound
end
