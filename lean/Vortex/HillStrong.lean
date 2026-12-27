-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.HillModel

@[expose] public section
noncomputable section

open Real Filter Metric
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.ClassicalHill

open CurlTests

variable {R ρ : ℝ}

private theorem curl_core (hr : 0 < R) (hρ : 0 < ρ) (I y : X) :
    curl (core R ρ I) y = (15 / (4*π*ρ*R^5)) • cross I y := by
  have hd : HasFDerivAt (core R ρ I)
      ((5 / (4*π*ρ*R^5)) • Swirl.qFDeriv I y) y :=
    ((Swirl.hasFDerivAt_q R I y).const_smul (5 / (4*π*ρ*R^5))).const_add
      ((1 / (2*π*ρ*R^3)) • I)
  rw [curl, hd.fderiv, Fin.sum_univ_three]
  simp only [_root_.smul_apply, Swirl.qFDeriv_apply, unit_inner]
  apply ext3 <;>
    simp +decide [cross0, cross1, cross2, unit_coord, smul_eq_mul] <;>
    field_simp [hr.ne', hρ.ne'] <;> ring

private theorem far_at (R ρ : ℝ) (I : X) {y : X} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (far R ρ I) y ∧ curl (far R ρ I) y = 0 := by
  let φ := SphereTest.phi R I
  let c := 1 / (2*π*ρ*R^3)
  have hφ : ContDiffAt ℝ 2 φ y :=
    (SheetAttainment.smooth_phi R I).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ φ) y :=
    hφ.fderiv_right (by norm_num)
  let G : (X →L[ℝ] ℝ) →L[ℝ] X :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L => WithLp.toLp 2 (fun i => L (unitVec i))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  constructor
  · have hg : ContDiffAt ℝ 1 (grad φ) y := G.contDiff.contDiffAt.comp y hd
    exact (contDiffAt_const (c := c)).smul hg
  · have hf : HasFDerivAt (far R ρ I) (c • G.comp (fderiv ℝ (fderiv ℝ φ) y)) y :=
      (G.hasFDerivAt.comp y (hd.differentiableAt one_ne_zero).hasFDerivAt).const_smul c
    have hs : IsSymmSndFDerivAt ℝ φ y := by
      apply hφ.isSymmSndFDerivAt
      simp [minSmoothness_of_isRCLikeNormedField]
    have h (i j : Axis) :
        fderiv ℝ (far R ρ I) y (unitVec i) j =
          fderiv ℝ (far R ρ I) y (unitVec j) i := by
      rw [hf.fderiv]
      exact congrArg (fun t : ℝ => c * t) (hs (unitVec i) (unitVec j))
    rw [curl, Fin.sum_univ_three]
    apply ext3 <;>
      simp +decide [cross0, cross1, cross2, unit_coord, h 0 1, h 0 2, h 1 2]

theorem curl_profile (hr : 0 < R) (hρ : 0 < ρ) (o I : X) {x : X}
    (hx : ‖x-o‖ ≠ R) :
    curl (profile R ρ o I) x =
      (Metric.ball o R).indicator (hillVorticity R ρ o I.ofLp) x := by
  have hn : ContinuousAt (fun y : X => ‖y-o‖) x :=
    (continuousAt_id.sub continuousAt_const).norm
  rcases lt_or_gt_of_ne hx with hi | ho
  · have hm : x ∈ ball o R := mem_ball.mpr (by rwa [dist_eq_norm])
    have he : profile R ρ o I =ᶠ[𝓝 x] fun y => core R ρ I (y-o) := by
      filter_upwards [hn.eventually_lt continuousAt_const hi] with y hy
      rw [profile, ite_eq_left hy]
    rw [Set.indicator_of_mem hm, curl, he.fderiv_eq, fderiv_comp_sub,
      hillVorticity, WithLp.toLp_ofLp]
    exact curl_core hr hρ I (x-o)
  · have hm : x ∉ ball o R := by simpa [mem_ball, dist_eq_norm] using ho.le
    have he : profile R ρ o I =ᶠ[𝓝 x] fun y => far R ρ I (y-o) := by
      filter_upwards [continuousAt_const.eventually_lt hn ho] with y hy
      rw [profile, ite_eq_right (not_lt.mpr hy.le)]
    rw [Set.indicator_of_notMem hm, curl, he.fderiv_eq, fderiv_comp_sub]
    exact (far_at R ρ I (norm_pos_iff.mp (hr.trans ho))).2

theorem split_profile (hr : 0 < R) {o I : X}
    (hc : Continuous (profile R ρ o I)) :
    MeasureCurl.SplitSmooth o R (profile R ρ o I) := by
  have ht : ContDiff ℝ 1 (fun x : X => x-o) := contDiff_id.sub contDiff_const
  have hi : ContDiff ℝ 1 (fun x => core R ρ I (x-o)) := by
    unfold core
    exact contDiff_const.add
      (((Cutoff.q_smooth R I).comp ht).const_smul (5 / (4*π*ρ*R^5)))
  refine ⟨hc, ⟨_, hi, ?_⟩, ⟨fun x => far R ρ I (x-o), ?_, ?_⟩⟩
  · rw [← closure_ball o hr.ne']
    intro x hx
    refine closure_minimal ?_ (isClosed_eq hc hi.continuous) hx
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    change profile R ρ o I y = core R ρ I (y-o)
    rw [profile, ite_eq_left hy]
  · intro x hx
    have hne : x-o ≠ 0 := sub_ne_zero.mpr hx
    exact ((far_at R ρ I hne).1.comp x ht.contDiffAt).contDiffWithinAt
  · intro x hx
    rw [Set.mem_compl_iff, mem_ball, dist_eq_norm] at hx
    rw [profile, ite_eq_right hx]

end Vortex.ClassicalHill
end
