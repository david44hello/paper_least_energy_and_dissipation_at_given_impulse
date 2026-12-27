-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.HillEnergy
public import Vortex.HillLip
public import Vortex.HillStrong
public import Vortex.HillWeak

@[expose] public section
noncomputable section

open MeasureTheory Real Filter Metric
open scoped InnerProductSpace Topology

namespace Vortex.ClassicalHill
open SwirlProfile MeasureCurl

variable {D : Region} (η : Cutoff D) {o : X} {R ρ : ℝ}

theorem representative (he : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hρ : 0 < ρ) (I : X) :
    ⇑(velocity η hr ρ o I) =ᵐ[volume] profile R ρ o I := by
  let c := 1/(2*π*ρ*R^3)
  let b := 2*R^2/35
  let T := Truncated.field hr o I
  let Q := vorticity η R ρ o I.ofLp
  have hb : b * (175/(8*π*ρ*R^7)) = 5/(4*π*ρ*R^5) := by
    unfold b
    field_simp
    ring
  change ⇑(c • T + b • Q : Flow) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (c • T) (b • Q),Lp.coeFn_smul c T,Lp.coeFn_smul b Q,
    Truncated.representative hr o I,SwirlProfile.rep η he hg I.ofLp ρ]
    with x hadd ht hq hT hQ
  change T x = _ at hT
  change Q x = _ at hQ
  rw [hadd,Pi.add_apply,ht,hq,Pi.smul_apply,Pi.smul_apply,hT,hQ]
  by_cases hx : ‖x-o‖ < R
  · have hm : x ∈ ball o R := mem_ball.mpr (by rwa [dist_eq_norm])
    rw [profile, ite_eq_left hx, SphereTest.sheet, ite_eq_left hx, Set.indicator_of_mem hm,
      HillTotals.swirlVorticity, smul_smul, hb]
    rfl
  · have hm : x ∉ ball o R := by simpa [mem_ball,dist_eq_norm] using hx
    rw [profile, ite_eq_right hx, SphereTest.sheet, ite_eq_right hx, Set.indicator_of_notMem hm,
      smul_zero,add_zero]
    rfl

theorem solenoidal (hr : 0 < R) (hd : CompactDensity) (ρ : ℝ) (o I : X) :
    velocity η hr ρ o I ∈ sol := by
  have hq : synth (qFamily η o) I.ofLp ∈ D.inside :=
    synth_mem (v := qFamily η o) (fun j => proj_mem D.inside (η.modeTests o) (.inr j)) _
  exact sol.add_mem (sol.smul_mem _ (Truncated.sheet_duality hd hr o I).1)
    (sol.smul_mem _ (sol.smul_mem _ hq.1))

theorem even_core (R ρ : ℝ) (I y : X) : core R ρ I (-y) = core R ρ I y := by
  simp [core, Swirl.q, inner_neg_right]

theorem core_orthogonal (R ρ : ℝ) (I y : X) :
    ⟪core R ρ I y,cross I y⟫_ℝ = 0 := by
  change ⟪core R ρ I y,Swirl.V I y⟫_ℝ = 0
  simp only [core,Swirl.q,inner_add_left,real_inner_smul_left,
    Swirl.inner_self_V, Swirl.inner_V_self, mul_zero, add_zero]

/-- Explicit construction of the ordinary Hill field used in the optimizer.
Only the two approximation results and Green's identity on the ball enter. -/
theorem data (he : D.set = ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hd : CompactDensity) (hs : ScalarDensity) (hρ : 0 < ρ) (I : X) :
    HillData R ρ o I (velocity η hr ρ o I) (vort η ρ o I) := by
  have hv := representative η he hr hg hρ I
  have hw : ⇑(vort η ρ o I) =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I.ofLp) :=
    η.hill_rep he hr hg hρ I.ofLp
  obtain ⟨K,hK⟩ := regular hr ρ o I
  have hc : ⇑(vort η ρ o I) =ᵐ[volume] curl (profile R ρ o I) := by
    filter_upwards [hw,off_sphere o hr] with x hx hn
    exact hx.trans (curl_profile hr hρ o I hn).symm
  refine ⟨weak_of_split hr (solenoidal η hr hd ρ o I) hv (split_profile hr hK.continuous) hc hd,
    hw, ⟨core R ρ I, ?_, even_core R ρ I⟩, energy η he hr hg hd hs hρ I, ?_, ⟨K,_,hK,hv⟩⟩
  · filter_upwards [hv] with x hx h
    rw [mem_ball,dist_eq_norm] at h
    rw [hx,profile,ite_eq_left h]
  · rw [helicity,L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hv,hw] with x hx hy
    rw [hx,hy,Pi.zero_apply]
    by_cases hm : x ∈ ball o R
    · rw [Set.indicator_of_mem hm]
      rw [mem_ball,dist_eq_norm] at hm
      rw [profile,ite_eq_left hm,hillVorticity, WithLp.toLp_ofLp,
        real_inner_smul_right,core_orthogonal,mul_zero]
    · rw [Set.indicator_of_notMem hm, inner_zero_right]

end Vortex.ClassicalHill
end
