-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.HillModel

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Vortex.ClassicalHill

theorem weak_of_split {v w : Flow} {f : X → X} {o : X} {R : ℝ}
    (hr : 0 < R) (hs : v ∈ sol) (hv : ⇑v =ᵐ[volume] f)
    (hf : MeasureCurl.SplitSmooth o R f) (hw : ⇑w =ᵐ[volume] curl f)
    (hd : MeasureCurl.CompactDensity) : HasVorticity v w := by
  have hf₂ : MemLp f 2 volume := by
    apply (Lp.memLp v).norm.mono' hf.continuous.aestronglyMeasurable
    filter_upwards [hv] with x hx
    simp [hx]
  constructor
  · exact hs
  intro g hg hc
  have hg₂ : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hc
  let G : Flow := hg₂.toLp g
  let C : Flow := (curl_mem hg hc).toLp (curl g)
  have hG : ⇑G =ᵐ[volume] g := hg₂.coeFn_toLp
  have hC : ⇑C =ᵐ[volume] curl g := (curl_mem hg hc).coeFn_toLp
  have hK : IsCompact (tsupport g) := hc
  have hz : ∀ᵐ x ∂volume, x ∉ tsupport g → C x = 0 := by
    filter_upwards [hC] with x hx h
    rw [hx]
    simp [curl, fderiv_of_notMem_tsupport ℝ h, cross]
  have hi : Integrable (fun x => ‖C x‖) volume := by
    have hl : IntegrableOn C (tsupport g) volume :=
      integrableOn_Lp_of_measure_ne_top C (by norm_num) hK.measure_lt_top.ne
    apply ((integrable_indicator_iff hK.measurableSet).mpr hl.norm).congr
    filter_upwards [hz] with x hx
    by_cases h : x ∈ tsupport g
    · simp [h]
    · simp [h, hx h]
  have rep {a b : X → X} (hab : a =ᵐ[volume] b) (p : X → X) :
      (∫ x, ⟪a x, p x⟫_ℝ) = ∫ x, ⟪b x, p x⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hab] with x hx
    rw [hx]
  have hm : MeasureCurl.IsCurl (ACmeasure.polar C hi) G := by
    intro a ha hac
    rw [ACmeasure.pairing_polar, rep hG (curl a), rep hC a]
    exact CurlIBP.smooth g a hg hc ha hac
  have hfi : Integrable (fun x => ‖f x‖) (ACmeasure.polar C hi).mass := by
    let _ := ACmeasure.finite_mass hi
    have hl : IntegrableOn (fun x => ‖f x‖) (tsupport g) (ACmeasure.polar C hi).mass :=
      hf.continuous.norm.continuousOn.integrableOn_compact hK
    apply ((integrable_indicator_iff hK.measurableSet).mpr hl).congr
    rw [ACmeasure.polar_mass]
    apply (ae_withDensity_iff (Lp.stronglyMeasurable C).measurable.norm.ennreal_ofReal).2
    filter_upwards [hz] with x hx hn
    by_cases h : x ∈ tsupport g
    · simp [h]
    · exact (hn (by simp [hx h])).elim
  have hp := (MeasureCurl.full_pairing hd hr hf hf₂ hw).2 (ACmeasure.polar C hi) G hm hfi
  rw [ACmeasure.pairing_polar, L2.inner_def, rep hG w, rep hC f] at hp
  rw [rep hv (curl g)]
  simpa only [real_inner_comm] using hp.symm

end Vortex.ClassicalHill
end
