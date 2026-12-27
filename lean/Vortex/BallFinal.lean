-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.BallMass
public import Vortex.SwirlingHill
public import Vortex.Joint

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Metric MeasureCurl

variable {D : Region} {o : X} {R ρ : ℝ}

namespace Cutoff
variable (η : Cutoff D)

theorem sphere_body (he : D.set = ball o R) (hr : 0 < R) (ρ : ℝ) :
    tensor ρ (fun i => D.core (D.kirchhoff (η.tests o) i)) =
      BlockValues.diag (4*π*ρ*R^3/3) (8*π*ρ*R^5/15) := by
  let k := D.kirchhoff (η.tests o)
  have hc (i : Six) : ⇑(D.core (k i)) =ᵐ[volume]
      (ball o R).indicator (Rigid.rigid o i) := by
    rw [← he]
    have ha : agrees D.set (k i) (Rigid.rigid o i) :=
      D.lift_agrees (η.test_agrees o i)
    have hv : ⇑(D.core (k i)) =ᵐ[volume] D.set.indicator (k i) :=
      MemLp.coeFn_toLp _
    filter_upwards [hv, ha] with x hx hy
    rw [hx]
    by_cases h : x ∈ D.set
    · simp [h, hy h]
    · simp [h]
  have hm (i j : Axis) :
      ⟪D.core (k (.inl i)), D.core (k (.inr j))⟫_ℝ = 0 := by
    rw [Ball.cutoff_pair measurableSet_ball (hc (.inl i)) (hc (.inr j))]
    apply Ball.parity o R (fun x => ⟪unitVec i, cross (unitVec j) x⟫_ℝ)
    intro x
    simp only [← CurlTests.crossB_apply, map_neg, inner_neg_right]
  ext i j
  change ρ * ⟪D.core (k i), D.core (k j)⟫_ℝ = _
  rcases i with i | i <;> rcases j with j | j
  · rw [Ball.cutoff_pair measurableSet_ball (hc (.inl i)) (hc (.inl j))]
    change ρ * (∫ _x in ball o R, ⟪unitVec i, unitVec j⟫_ℝ) = _
    rw [setIntegral_const, smul_eq_mul, Measure.real,
      EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity), unit_inner]
    simp [BlockValues.diag, Matrix.one_apply, CurlTests.unit_coord, eq_comm]
    split <;> ring
  · rw [hm, mul_zero]
    rfl
  · rw [real_inner_comm, hm, mul_zero]
    rfl
  · rw [Ball.cutoff_pair measurableSet_ball (hc (.inr i)) (hc (.inr j))]
    change ρ * (∫ x in ball o R,
      ⟪cross (unitVec i) (x-o), cross (unitVec j) (x-o)⟫_ℝ) = _
    rw [Ball.rotation_pair o _ _ hr, unit_inner]
    simp [BlockValues.diag, Matrix.one_apply, CurlTests.unit_coord, eq_comm]
    split <;> ring

theorem sphere_added (he : D.set = ball o R) (hd : CompactDensity)
    (hs : ScalarDensity) (hr : 0 < R) (hg : Region.BallGreen o R) (ρ : ℝ) :
    let k := D.kirchhoff (η.tests o)
    tensor ρ (fun i => k i - D.core (k i)) =
      BlockValues.diag (2*π*ρ*R^3/3) 0 := by
  have hm := η.sphere_mass he hd hs hr hg ρ
  unfold virtual at hm
  have h := D.body_plus_added ρ (D.kirchhoff (η.tests o))
  rw [hm, η.sphere_body he hr ρ, ← sub_eq_iff_eq_add'] at h
  dsimp only
  rw [← h]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases hij : i = j <;>
    simp [BlockValues.diag, hij]
  ring

/-- Corollary 1(1). The sharp ball bound for both prescribed impulses. -/
theorem ball_energy (he : D.set = ball o R) (hd : CompactDensity)
    (hs : ScalarDensity) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hex : D.ExteriorExact) (hed : D.ExteriorDensity) (hρ : 0 < ρ) (I L : X) :
    let B := ‖I‖^2/(4*π*ρ*R^3) + 15*‖L‖^2/(16*π*ρ*R^5)
    let u₀ := synth (D.kirchhoff (η.tests o))
      (Sum.elim ((2*π*ρ*R^3)⁻¹ • I).ofLp ((8*π*ρ*R^5/15)⁻¹ • L).ofLp)
    u₀ ∈ admissible D.set ∧ η.impulse o ρ u₀ = Sum.elim I.ofLp L.ofLp ∧
    kinetic ρ u₀ = B ∧
    ∀ u ∈ admissible D.set, η.impulse o ρ u = Sum.elim I.ofLp L.ofLp →
      B ≤ kinetic ρ u ∧ (kinetic ρ u = B ↔ u = u₀) := by
  have h := η.sphere_energy hex hed o hρ hr
    (η.sphere_mass he hd hs hr hg ρ) I.ofLp L.ofLp
  dsimp only at h
  rw [Swirl.dotProduct_self_eq_norm_sq I, Swirl.dotProduct_self_eq_norm_sq L] at h
  exact h

theorem synth_translation (he : D.set = ball o R) (hd : CompactDensity)
    (hs : ScalarDensity) (hr : 0 < R) (b : X) :
    synth (D.kirchhoff (η.tests o)) (Sum.elim b.ofLp (0 : X).ofLp) =
      Truncated.field hr o b := by
  have ha := synth_agrees (v := D.kirchhoff (η.tests o)) (f := Rigid.rigid o)
    (fun i => D.lift_agrees (η.test_agrees o i)) (Sum.elim b.ofLp (0 : X).ofLp)
  apply D.potential_unique
    (synth_mem (v := D.kirchhoff (η.tests o))
      (fun i => D.lift_mem (η.test_sol Solenoidal.div_curl o i)) _)
    (sheet_potential he hd hs hr b) ha
  filter_upwards [Truncated.representative hr o b] with x hx h
  rw [he, mem_ball, dist_eq_norm] at h
  rw [hx, SphereTest.sheet, ite_eq_left h, Rigid.rigid_synth]
  change b = b + cross 0 (x-o)
  simp [← CurlTests.crossB_apply]

/-- At zero angular impulse the unique optimizer is the translating sheet. -/
theorem ball_sheet (he : D.set = ball o R) (hd : CompactDensity)
    (hs : ScalarDensity) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hex : D.ExteriorExact) (hed : D.ExteriorDensity) (hρ : 0 < ρ) (I : X) :
    let B := ‖I‖^2/(4*π*ρ*R^3)
    let u₀ := Truncated.field hr o ((2*π*ρ*R^3)⁻¹ • I)
    u₀ ∈ admissible D.set ∧ η.impulse o ρ u₀ = Sum.elim I.ofLp 0 ∧
    kinetic ρ u₀ = B ∧
    ∀ u ∈ admissible D.set, η.impulse o ρ u = Sum.elim I.ofLp 0 →
      B ≤ kinetic ρ u ∧ (kinetic ρ u = B ↔ u = u₀) := by
  have h := η.ball_energy he hd hs hr hg hex hed hρ I 0
  dsimp only at h
  rw [smul_zero, η.synth_translation he hd hs hr, norm_zero,
    show (0 : ℝ)^2 = 0 by norm_num, mul_zero, zero_div, add_zero] at h
  exact h

theorem hill_impulse (he : D.set = ball o R) (hr : 0 < R)
    (hg : Region.BallGreen o R) (hl : D.LocalExact) (hb : D.Inversion)
    (hd : CompactDensity) (hρ : 0 < ρ) {I : X} {v w : Flow}
    (h : SwirlProfile.HillData R ρ o I v w) :
    v ∈ admissible D.set ∧ η.impulse o ρ v = Sum.elim I.ofLp 0 := by
  obtain ⟨s, hs, z, hz, hv, hp, _⟩ :=
    SwirlProfile.optimizer η he hr hg hl hb hd hρ one_pos h 0
  have hzero (x : X) : Swirl.V 0 x = 0 := map_zero (CurlTests.crossB.flip x)
  have hs0 : s = 0 := by
    apply Lp.ext
    filter_upwards [hs, Lp.coeFn_zero X 2 (volume : Measure X)] with x hx hx0
    rw [hx, hx0]
    by_cases hm : x ∈ ball o R <;>
      simp [SwirlProfile.extension, hm, HillTotals.swirlVelocity, Swirl.t, hzero]
  rw [hs0, add_zero] at hv hp
  exact ⟨confined_admissible hv hz, hp⟩

end Cutoff

namespace SwirlProfile.HillData

variable {I : X} {v w : Flow}

theorem energy_ratio (h : HillData R ρ o I v w) :
    kinetic ρ v = (10/7) * (‖I‖^2/(4*π*ρ*R^3)) := by
  rw [h.energy]
  ring

theorem translation_energy (h : HillData R ρ o I v w)
    (hd : CompactDensity) (hs : ScalarDensity) (hr : 0 < R) (hρ : 0 < ρ) :
    let U := (2*π*ρ*R^3)⁻¹ • I
    ‖I‖ = 2*π*ρ*R^3 * ‖U‖ ∧
    kinetic ρ v = (10/7)*π*ρ*R^3*‖U‖^2 ∧
    kinetic ρ v = (10/7) * kinetic ρ (Truncated.field hr o U) := by
  intro U
  have hm : 0 < 2*π*ρ*R^3 := by positivity
  have hu : ‖I‖ = 2*π*ρ*R^3 * ‖U‖ := by
    unfold U
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm),
      ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  have hv : kinetic ρ v = (10/7)*π*ρ*R^3*‖U‖^2 := by
    rw [h.energy_ratio, hu]
    field_simp
    ring
  refine ⟨hu, hv, ?_⟩
  rw [hv, kinetic, Truncated.norm_sq hd hs hr]
  ring

end SwirlProfile.HillData

end Vortex
end
