-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Definitions
public import Vortex.PeriodBridge
public import Vortex.MeanZero

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Region

variable {D : Region} {κ ι : Type}

variable {γ : ℝ → X} {f g : X → X}

theorem ExteriorLoop.continuous_pair (hγ : D.ExteriorLoop γ)
    (hf : ContDiffOn ℝ 1 f (closure D.set)ᶜ) :
    Continuous (fun t => ⟪f (γ t),deriv γ t⟫_ℝ) :=
  (hf.continuousOn.comp_continuous hγ.smooth.continuous hγ.exterior).inner
    (hγ.smooth.continuous_deriv le_rfl)

/-- Integrate the derivative of a single-valued potential around a closed loop. -/
theorem ExteriorLoop.congr (hγ : D.ExteriorLoop γ)
    (hf : ContDiffOn ℝ 1 f (closure D.set)ᶜ)
    (hg : ContDiffOn ℝ 1 g (closure D.set)ᶜ)
    {φ : X → ℝ} (hφ : ContDiffOn ℝ 1 φ (closure D.set)ᶜ)
    (he : Set.EqOn (grad φ) (f-g) (closure D.set)ᶜ) :
    lineIntegral γ f = lineIntegral γ g := by
  let F := fun t => ⟪f (γ t),deriv γ t⟫_ℝ
  let G := fun t => ⟪g (γ t),deriv γ t⟫_ℝ
  have hF : IntervalIntegrable F volume 0 1 :=
    (hγ.continuous_pair hf).intervalIntegrable _ _
  have hG : IntervalIntegrable G volume 0 1 :=
    (hγ.continuous_pair hg).intervalIntegrable _ _
  have hd (t : ℝ) : HasDerivAt (φ ∘ γ) (F t - G t) t := by
    have h1 := (hφ.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds (hγ.exterior t))).differentiableAt (by simp)
    have h2 := h1.hasFDerivAt.comp_hasDerivAt t
      ((hγ.smooth.differentiable (by simp) t).hasDerivAt)
    rwa [← MeanZero.grad_pair, he (hγ.exterior t), Pi.sub_apply, inner_sub_left] at h2
  change (∫ t in (0:ℝ)..1, F t) = ∫ t in (0:ℝ)..1, G t
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub hF hG,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hF.sub hG)]
  simp [hγ.closed]

variable {P : Flow →ₗ[ℝ] (κ → ℝ)} {cycles : κ → ℝ → X}

/-- The whole-space solenoidal projection of a wire preserves every period. -/
theorem wire_period (hw : D.Weyl) (hg : D.GradientOn)
    (hr : D.PeriodsOn P cycles) (hγ : ∀ j, D.ExteriorLoop (cycles j))
    {b : Flow} (hb : b ∈ (exteriorTests D.set)ᗮ)
    (ha : agrees (closure D.set)ᶜ b f) (hs : ContDiffOn ℝ 1 f (closure D.set)ᶜ) :
    sol.starProjection b ∈ admissible D.set ∧
    ∀ j, P (sol.starProjection b) j = lineIntegral (cycles j) f := by
  let p : Flow := sol.starProjection b
  have horth : b - p ∈ solᗮ := sol.sub_starProjection_mem_orthogonal b
  have hu : p ∈ admissible D.set := (period_lift (P := (0 : Flow →ₗ[ℝ] (κ → ℝ))) Solenoidal.div_curl
    (fun _ _ => rfl) b hb).1
  obtain ⟨k,hk,hk'⟩ := hw _ hu
  have hdiff : agrees (closure D.set)ᶜ (b - p) (f-k) := by
    filter_upwards [ha,hk,Lp.coeFn_sub b p] with x h1 h2 hx h
    rw [hx,Pi.sub_apply,h1 h,h2 h]
    rfl
  obtain ⟨φ,hφ,he⟩ := hg _ horth
    (f-k) hdiff (hs.sub hk')
  exact ⟨hu, fun j => (hr _ hu k hk hk' j).trans ((hγ j).congr hs hk' hφ he).symm⟩

variable [Fintype κ] [DecidableEq κ] [Fintype ι]

/-- Interior cycles may be finite signed sums of loops in distinct components.
The linking input is the integer combination of their exterior circulations. -/
theorem chain_basis (hp : D.PotentialExact) (hd : D.ExteriorDensity)
    (hx : D.VanishingPeriods P) (hw : D.Weyl) (hg : D.GradientOn)
    (hr : D.PeriodsOn P cycles) (hγ : ∀ j, D.ExteriorLoop (cycles j))
    (α : ι → ℝ → X) (b : ι → Flow) (A : κ → ι → ℤ)
    (hb : ∀ i, b i ∈ (exteriorTests D.set)ᗮ)
    (ha : ∀ i, agrees (closure D.set)ᶜ (b i) (wire (α i)))
    (hs : ∀ i, ContDiffOn ℝ 1 (wire (α i)) (closure D.set)ᶜ)
    (hlink : ∀ k j, (∑ i, (A k i : ℝ) * lineIntegral (cycles j) (wire (α i))) =
      if j = k then 1 else 0) :
    let a := fun k => synth (fun i => sol.starProjection (b i)) (fun i => (A k i : ℝ))
    let e := fun k => D.outer.starProjection (a k)
    (∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1) ∧
    (∀ u ∈ D.harmonic, synth e (P u) = u) ∧
    LinearIndependent ℝ e ∧ (gram ℝ e).PosDef ∧
    Module.finrank ℝ D.harmonic = Fintype.card κ ∧
    ∀ f : κ → Flow, (∀ k, f k ∈ D.harmonic ∧ P (f k) = Pi.single k 1) → f = e := by
  have hh (i : ι) := wire_period hw hg hr hγ (hb i) (ha i) (hs i)
  let a := fun k => synth (fun i => sol.starProjection (b i)) (fun i => (A k i : ℝ))
  refine harmonic_basis (period_characterization hp hd hx) a
    (fun k => synth_mem (v := fun i => sol.starProjection (b i)) (fun i => (hh i).1) _) ?_
  intro k
  ext j
  simp only [a, synth, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, fun i => (hh i).2 j, hlink, Pi.single_apply]

end Vortex.Region
end
