-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.Modes

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.SmoothAxis

set_option autoImplicit false

variable {a o : X} {R : ℝ → X → X}

theorem parameter_integral (D : Region) (F G : ℝ → X → ℝ)
    (hF : ∀ s, Integrable (F s) (volume.restrict D.set))
    (hG : Continuous (fun p : ℝ × X => G p.1 p.2))
    (hder : ∀ s x, HasDerivAt (fun t => F t x) (G s x) s) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in D.set, F s x) (∫ x in D.set, G t x) t := by
  have hGt : Continuous (G t) := hG.comp (show Continuous (fun x : X => (t,x)) by fun_prop)
  have hK := (isCompact_closedBall t 1).prod D.bounded.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hbound : IntegrableOn (fun _ : X => C) D.set volume :=
    integrableOn_const D.bounded.measure_lt_top.ne
  have hdom : ∀ᵐ x ∂volume.restrict D.set, ∀ s ∈ Metric.closedBall t 1, ‖G s x‖ ≤ C := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx s hs
    exact hC (s, x) ⟨hs, subset_closure hx⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict D.set) (F := F) (F' := G) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    (hF t) hGt.aestronglyMeasurable hdom hbound.integrable
    (ae_of_all _ fun x s _ => hder s x)).2

theorem hasDerivAt_testIntegral (D : Region) (hR : Rotation a o R)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in D.set, φ (R s x))
      (∫ x in D.set, ⟪cross a (x - o), grad (fun z => φ (R t z)) x⟫_ℝ) t := by
  exact parameter_integral D (fun s x => φ (R s x))
    (fun s x => ⟪cross a (x - o), grad (fun z => φ (R s z)) x⟫_ℝ)
    (fun s => ((hR.pullback φ hφ hc s).1.continuous.integrable_of_hasCompactSupport
      (hR.pullback φ hφ hc s).2).restrict)
    (hR.continuous_deriv φ hφ hc) (hR.chain_rule φ hφ hc) t

/-- Weak rotational invariance is equivalent to vanishing flux against
every smooth compactly supported scalar test. -/
theorem invariant_iff_zeroFlux (D : Region) (hR : Rotation a o R) :
    (∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t : ℝ,
      (∫ x in D.set, φ (R t x)) = ∫ x in D.set, φ x) ↔
    (∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x in D.set, ⟪cross a (x - o), grad φ x⟫_ℝ) = 0) := by
  constructor
  · intro h φ hφ hc
    have hconst : (fun s : ℝ => ∫ x in D.set, φ (R s x)) =
        (fun _ : ℝ => ∫ x in D.set, φ x) :=
      funext (h φ hφ hc)
    have hd := hasDerivAt_testIntegral D hR hφ hc 0
    rw [hconst, hR.at_zero] at hd
    exact hd.unique (hasDerivAt_const (0 : ℝ) (∫ x in D.set, φ x))
  · intro h φ hφ hc t
    let I : ℝ → ℝ := fun s => ∫ x in D.set, φ (R s x)
    have hI (s : ℝ) : HasDerivAt I 0 s := by
      obtain ⟨hs, hk⟩ := hR.pullback φ hφ hc s
      have hd := hasDerivAt_testIntegral D hR hφ hc s
      rw [h (fun z => φ (R s z)) hs hk] at hd
      exact hd
    have hf : Differentiable ℝ I := fun s => (hI s).differentiableAt
    have he := is_const_of_deriv_eq_zero hf (fun s => (hI s).deriv) t 0
    simpa only [I, hR.at_zero, id_eq] using he

end Vortex.SmoothAxis
end
