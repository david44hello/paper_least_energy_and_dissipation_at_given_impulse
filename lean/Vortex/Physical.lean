-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Principal
public import Vortex.VelocityGradient
public import Vortex.WeakCurl

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Metric

namespace Vortex.Cutoff
open MeasureCurl Strain ClassicalHill

variable {D : Region} (η : Cutoff D) {o : X} {R ρ μ : ℝ}

/-- For a ball with the stated Green, inversion and density inputs, Hill's
velocity attains the least integrated strain rate at prescribed linear
impulse. Equality identifies the velocity in L². -/
theorem hill_strain (he : D.set = ball o R) (hr : 0 < R)
    (hg : Region.BallGreen o R) (hb : D.Inversion)
    (hd : CompactDensity) (hs : ScalarDensity) (hS : SobolevDensity)
    (hρ : 0 < ρ) (hμ : 0 < μ) (I : X) :
    let v := velocity η hr ρ o I
    let z := vort η ρ o I
    let B := 15*μ*‖I‖^2/(2*π*ρ^2*R^5)
    v ∈ admissible D.set ∧ HasVorticity v z ∧
    η.impulse o ρ v = Sum.elim I.ofLp 0 ∧
    (∃ H, VelocityGradient v H ∧ strainCost μ H = B) ∧
    ∀ (u w : Flow) (G : DerivTensor), VelocityGradient u G → HasVorticity u w →
      u ∈ admissible D.set → η.impulse o ρ u ∘ Sum.inl = I.ofLp →
      B ≤ strainCost μ G ∧ (strainCost μ G = B ↔ u = v) := by
  intro v z B
  have hh := data η he hr hg hd hs hρ I
  obtain ⟨hv,hi⟩ := η.hill_impulse he hr hg D.local_exact hb hd hρ hh
  have h := η.hill_minimum he hr hg hb hρ hμ I.ofLp
  dsimp only at h
  rw [Swirl.dotProduct_self_eq_norm_sq I] at h
  obtain ⟨hz,_,_,_,hcost,hmin⟩ := h
  have hc : HasVorticity v z := hh.curl
  obtain ⟨H,hH,_,hΦ⟩ := hS.exists_gradient hc
  refine ⟨hv,hc,hi,⟨H,hH,(hΦ μ).trans hcost⟩,?_⟩
  intro u w G hG hu ha hp
  have hn : volume (frontier D.set) = 0 := by
    rw [he,frontier_ball o hr.ne']
    exact Measure.addHaar_sphere_of_ne_zero (volume : Measure X) o hr.ne'
  have hw := hu.mem_inside_of_admissible (D := D) ha hn
  have hwI := (η.linear_part hu hw o ρ).symm.trans hp
  obtain ⟨hle,heq⟩ := hmin w hw hwI
  rw [hG.strainCost_eq_dissipation hu μ]
  refine ⟨hle,?_⟩
  constructor
  · intro h'
    have hz' : w = z := Lp.ext ((heq.mp h').trans hh.profile.symm)
    subst w
    exact (hb z hz).unique hu hc
  · intro he'
    have ht : HasVorticity u z := he'.symm ▸ hc
    rw [hu.unique ht]
    exact hcost

end Vortex.Cutoff
end
