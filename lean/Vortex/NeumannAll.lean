-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Neumann
public import Vortex.Solenoidal
public import Vortex.RigidBody
public import Vortex.MeanZero

@[expose] public section
noncomputable section

open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex

namespace Rigid

def motion (o : X) (q : Six → ℝ) : X → X :=
  RigidBody.rigidVelocity (WithLp.toLp 2 (q ∘ Sum.inl))
    (WithLp.toLp 2 (q ∘ Sum.inr)) o

theorem curl_motion (o : X) (q : Six → ℝ) (x : X) :
    curl (motion o q) x = (2 : ℝ) • (WithLp.toLp 2 (q ∘ Sum.inr) : X) := by
  let U : X := WithLp.toLp 2 (q ∘ Sum.inl)
  let Ω : X := WithLp.toLp 2 (q ∘ Sum.inr)
  change curl (RigidBody.rigidVelocity U Ω o) x = (2 : ℝ) • Ω
  rw [← CurlTests.curl_linear Ω o x]
  unfold curl
  rw [(RigidBody.rigid_deriv U Ω o x).fderiv, (CurlTests.linear_deriv Ω o x).fderiv]

/-- The distributional vorticity in the open interior is twice the rotation. -/
theorem interior_curl {D : Region} {u : Flow} {o : X} {q : Six → ℝ}
    (hu : agrees D.set u (motion o q)) {g : X → X}
    (hg : ContDiff ℝ ∞ g) (ht : tsupport g ⊆ D.set) :
    (∫ x, ⟪u x, curl g x⟫_ℝ) =
      ∫ x, ⟪(2 : ℝ) • (WithLp.toLp 2 (q ∘ Sum.inr) : X), g x⟫_ℝ := by
  obtain ⟨η⟩ := D.has_cutoff
  let v := η.value • motion o q
  have hr : ContDiff ℝ ∞ (motion o q) := by
    unfold motion RigidBody.rigidVelocity
    simp only [← CurlTests.crossB_apply]
    fun_prop
  have hv : ContDiff ℝ ∞ v := η.smooth.smul hr
  have hc : HasCompactSupport v := η.compact.smul_right
  have hgc : HasCompactSupport g :=
    D.bounded.isCompact_closure.of_isClosed_subset (isClosed_tsupport g)
      (ht.trans subset_closure)
  have he (x : X) (hx : x ∈ tsupport g) : v =ᶠ[𝓝 x] motion o q := by
    filter_upwards [η.near x (subset_closure (ht hx))] with y hy
    simp [v, hy]
  calc
    _ = ∫ x, ⟪v x, curl g x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hu] with x ha
      by_cases hx : x ∈ tsupport g
      · rw [ha (ht hx), (he x hx).eq_of_nhds]
      · simp [curl, fderiv_of_notMem_tsupport ℝ hx, cross]
    _ = ∫ x, ⟪curl v x, g x⟫_ℝ := CurlIBP.smooth v g hv hc hg hgc
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      by_cases hx : x ∈ tsupport g
      · rw [← curl_motion o q x]
        dsimp only [curl]
        rw [(he x hx).fderiv_eq]
      · simp [image_eq_zero_of_notMem_tsupport hx]

end Rigid

namespace Region

variable {D : Region} {u : Flow} {f : X → X} {φ ψ : X → ℝ}

/-- The Neumann testing equation cancels the two parts of every
global gradient test. -/
theorem Matched.solenoidal (hm : D.Matched f φ)
    (hn : volume (frontier D.set) = 0)
    (hi : agrees D.set u f) (he : agrees (closure D.set)ᶜ u (grad φ)) :
    u ∈ sol := by
  have ho : agrees D.setᶜ u (grad φ) := by
    have hb : ∀ᵐ x ∂volume, x ∉ frontier D.set := by simpa [ae_iff] using hn
    filter_upwards [he, hb] with x hx hb h
    exact hx (fun hcl => hb ⟨hcl, fun ha => h (interior_subset ha)⟩)
  suffices hs : gradients ≤ (innerSL ℝ u).ker from
    (Submodule.mem_orthogonal' gradients u).mpr fun g hg => hs hg
  rw [gradients, Submodule.span_le]
  rintro g ⟨χ, hχ, hc, hg⟩
  change ⟪u, g⟫_ℝ = 0
  have part {s : Set X} {v : X → X} (hs : MeasurableSet s) (hv : agrees s u v) :
      (∫ x in s, ⟪u x, g x⟫_ℝ) = ∫ x in s, ⟪v x, grad χ x⟫_ℝ := by
    apply integral_congr_ae
    apply (ae_restrict_iff' hs).mpr
    filter_upwards [hv, hg] with x hx hy h
    rw [hx h, hy]
  rw [L2.inner_def, ← integral_add_compl D.isOpen.measurableSet
    (L2.integrable_inner (𝕜 := ℝ) u g), part D.isOpen.measurableSet hi,
    part D.isOpen.measurableSet.compl ho, hm χ hχ hc, add_neg_cancel]

theorem Matched.mem_potential (hm : D.Matched f φ)
    (hd : D.ExteriorDensity) (hn : volume (frontier D.set) = 0)
    (hi : agrees D.set u f) (he : D.PotentialOn u φ) :
    u ∈ D.potential := by
  have h : gradients ⊔ vanish D.setᶜ ≤ D.outerᗮ := by
    apply sup_le
    · exact (Submodule.le_orthogonal_orthogonal gradients).trans
        (Submodule.orthogonal_le (show D.outer ≤ gradientsᗮ from inf_le_left))
    · exact fun v hv => (Submodule.mem_orthogonal D.outer v).mpr
        (fun _ hw => disjoint_inner hw.2 hv)
  exact ⟨hm.solenoidal hn hi he.2.2,
    Submodule.topologicalClosure_minimal _ h D.outer.isClosed_orthogonal (hd u φ he)⟩

end Region

namespace Cutoff

variable {D : Region} (η : Cutoff D)

theorem kirchhoff_rigid (o : X) (q : Six → ℝ) :
    let u := synth (D.kirchhoff (η.tests o)) q
    u ∈ D.potential ∧ agrees D.set u (Rigid.motion o q) := by
  have ha := synth_agrees (v := D.kirchhoff (η.tests o)) (f := Rigid.rigid o)
    (fun i => D.lift_agrees (η.test_agrees o i)) q
  simp only [Rigid.rigid_synth] at ha
  exact ⟨synth_mem (v := D.kirchhoff (η.tests o))
    (fun i => D.lift_mem (η.test_sol Solenoidal.div_curl o i)) q, ha⟩

/-- The aggregate Kirchhoff velocity has a single normalized exterior
potential satisfying the weak Neumann equation for the full rigid motion. -/
theorem neumann_all (hex : D.ExteriorExact) (hn : volume (frontier D.set) = 0)
    (o : X) (q : Six → ℝ) :
    ∃ φ : X → ℝ, D.PotentialOn (synth (D.kirchhoff (η.tests o)) q) φ ∧
      D.Matched (Rigid.motion o q) φ := by
  obtain ⟨hu, hi⟩ := η.kirchhoff_rigid o q
  obtain ⟨φ, he⟩ := hex _ (D.potential_admissible Solenoidal.div_curl hu)
  exact ⟨φ, he, Region.neumann hn hu.1 hi he⟩

theorem neumann_unique (hd : D.ExteriorDensity) (hn : volume (frontier D.set) = 0)
    {o : X} {q : Six → ℝ} {u : Flow} {φ : X → ℝ}
    (hi : agrees D.set u (Rigid.motion o q))
    (he : D.PotentialOn u φ) (hm : D.Matched (Rigid.motion o q) φ) :
    u = synth (D.kirchhoff (η.tests o)) q := by
  obtain ⟨hk, ha⟩ := η.kirchhoff_rigid o q
  exact D.potential_unique (hm.mem_potential hd hn hi he) hk hi ha

end Cutoff

namespace Region

variable {D : Region}

/-- Existence and uniqueness in L² for every prescribed rigid motion. -/
theorem neumann_existsUnique (hex : D.ExteriorExact) (hd : D.ExteriorDensity)
    (hn : volume (frontier D.set) = 0) (o : X) (q : Six → ℝ) :
    ∃! u : Flow, agrees D.set u (Rigid.motion o q) ∧
      ∃ φ : X → ℝ, D.PotentialOn u φ ∧ D.Matched (Rigid.motion o q) φ := by
  obtain ⟨η⟩ := D.has_cutoff
  refine ⟨synth (D.kirchhoff (η.tests o)) q,
    ⟨(η.kirchhoff_rigid o q).2, η.neumann_all hex hn o q⟩, ?_⟩
  rintro u ⟨hi, φ, he, hm⟩
  exact η.neumann_unique hd hn hi he hm

/-- A nonzero constant fails the exterior weighted L² normalization
in three dimensions. -/
private theorem weighted_const_zero {c : ℝ}
    (h : IntegrableOn (fun x : X => (c / (1 + ‖x‖)) ^ 2) (closure D.set)ᶜ) :
    c = 0 := by
  have hc : Continuous (fun x : X => (c / (1 + ‖x‖)) ^ 2) :=
    (continuous_const.div (continuous_const.add continuous_norm)
      (fun x => (show (0:ℝ) < 1 + ‖x‖ by positivity).ne')).pow 2
  have hi : IntegrableOn (fun x : X => (c / (1 + ‖x‖)) ^ 2) (closure D.set) :=
    hc.continuousOn.integrableOn_compact D.bounded.isCompact_closure
  have hall : Integrable (fun x : X => (c / (1 + ‖x‖)) ^ 2) := by
    simpa [IntegrableOn] using hi.union h
  have hr := (integrable_fun_norm_addHaar (E := X) (μ := volume)
    (f := fun r : ℝ => (c / (1 + r)) ^ 2)).mp hall
  rw [show Module.finrank ℝ X = 3 by simp [X, Axis]] at hr
  have ht : IntegrableOn (fun r : ℝ => r ^ 2 * (c / (1 + r)) ^ 2) (Set.Ioi 1) :=
    hr.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hb : IntegrableOn (fun _ : ℝ => (c / 2) ^ 2) (Set.Ioi 1) := by
    apply ht.integrable.mono' continuous_const.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 1 < r at hr
    have hr₀ : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, div_pow, mul_comm (r ^ 2),
      div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r - 1)]) (sq_nonneg c)
  have hz : (∫ _r in Set.Ioi (1 : ℝ), (c / 2) ^ 2) = 0 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioi, ENNReal.toReal_top, zero_smul]
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ : ℝ => sq_nonneg (c / 2)) hb).mp hz
  have hs : (c / 2) ^ 2 = 0 := Measure.eqOn_open_of_ae_eq he isOpen_Ioi
    continuous_const.continuousOn continuous_const.continuousOn
    (show (2 : ℝ) ∈ Set.Ioi 1 from one_lt_two)
  simpa using hs

variable {u : Flow} {φ ψ : X → ℝ}

theorem PotentialOn.fderiv_eq (hφ : D.PotentialOn u φ) (hψ : D.PotentialOn u ψ) :
    Set.EqOn (fderiv ℝ φ) (fderiv ℝ ψ) (closure D.set)ᶜ := by
  have ho : IsOpen (closure D.set)ᶜ := isClosed_closure.isOpen_compl
  have cont {g : X → ℝ} (hg : ContDiffOn ℝ ∞ g (closure D.set)ᶜ) :
      ContinuousOn (fderiv ℝ g) (closure D.set)ᶜ := by
    intro x hx
    have hd : ContDiffAt ℝ 0 (fderiv ℝ g) x :=
      (hg.contDiffAt (ho.mem_nhds hx)).fderiv_right (by
        rw [zero_add]
        exact WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    exact hd.continuousAt.continuousWithinAt
  refine Measure.eqOn_open_of_ae_eq (show fderiv ℝ φ =ᵐ[volume.restrict (closure D.set)ᶜ] fderiv ℝ ψ from ?_) ho (cont hφ.1) (cont hψ.1)
  apply (ae_restrict_iff' ho.measurableSet).mpr
  filter_upwards [hφ.2.2, hψ.2.2] with x ha hb hx
  apply ContinuousLinearMap.ext
  intro v
  rw [← MeanZero.grad_pair, ← MeanZero.grad_pair, ← ha hx, ← hb hx]

/-- Weighted normalization fixes the additive constant on a connected
exterior. Interior values of the scalar remain free. -/
theorem PotentialOn.unique (hφ : D.PotentialOn u φ) (hψ : D.PotentialOn u ψ)
    (hconn : IsPreconnected (closure D.set)ᶜ) :
    Set.EqOn φ ψ (closure D.set)ᶜ := by
  have ho : IsOpen (closure D.set)ᶜ := isClosed_closure.isOpen_compl
  have hdφ := hφ.1.differentiableOn (by simp)
  have hdψ := hψ.1.differentiableOn (by simp)
  have hz (y : X) (hy : y ∈ (closure D.set)ᶜ) : fderiv ℝ (φ - ψ) y = 0 := by
    rw [fderiv_sub (hdφ.differentiableAt (ho.mem_nhds hy))
      (hdψ.differentiableAt (ho.mem_nhds hy)), hφ.fderiv_eq hψ hy, sub_self]
  intro x hx
  have he (y : X) (hy : y ∈ (closure D.set)ᶜ) : φ y - ψ y = φ x - ψ x := by
    change (φ - ψ) y = (φ - ψ) x
    apply ho.is_const_of_fderiv_eq_zero hconn (hdφ.sub hdψ) hz <;> assumption
  apply sub_eq_zero.mp
  apply weighted_const_zero (D := D)
  apply (hφ.2.1.sub hψ.2.1).integrable_sq.congr
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ae_of_all
  intro y hy
  change (φ y / (1 + ‖y‖) - ψ y / (1 + ‖y‖)) ^ 2 =
    ((φ x - ψ x) / (1 + ‖y‖)) ^ 2
  rw [← sub_div, he y hy]

end Region

end Vortex
end
