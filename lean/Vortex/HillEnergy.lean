-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.HillModel

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex.ClassicalHill

open SwirlProfile

theorem energy {D : Region} (η : Cutoff D) {o : X} {R ρ : ℝ}
    (he : D.set = Metric.ball o R) (hr : 0 < R) (hg : Region.BallGreen o R)
    (hd : MeasureCurl.CompactDensity) (hs : MeasureCurl.ScalarDensity)
    (hρ : 0 < ρ) (I : X) :
    kinetic ρ (velocity η hr ρ o I) = 5*‖I‖^2/(14*π*ρ*R^3) := by
  have ht : Truncated.field hr o I ∈ D.insideᗮ := by
    apply D.gradients_inside (Truncated.field hr o I) (fun y => ⟪I,y⟫_ℝ)
    · filter_upwards [Truncated.representative hr o I] with x hx h
      rw [he, Metric.mem_ball, dist_eq_norm] at h
      rw [hx, SphereTest.sheet, ite_eq_left h, grad_linear]
    · exact contDiff_const.inner ℝ contDiff_id
  have hm : synth (qFamily η o) I.ofLp ∈ D.inside :=
    synth_mem (v := qFamily η o)
      (fun j => proj_mem D.inside (η.modeTests o) (.inr j)) I.ofLp
  have ho := Submodule.inner_left_of_mem_orthogonal hm ht
  have hG : gram ℝ (qFamily η o) =
      (24*π*R^7/175) • (1 : Matrix Axis Axis ℝ) := by
    ext i j
    exact congrArg (fun M : Matrix Six Six ℝ => M (.inr i) (.inr j))
      (η.ball_gram he hr hg)
  have hq := (tensor_pairing 1 (qFamily η o) I.ofLp I.ofLp).symm
  rw [one_mul, tensor, one_smul, hG, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, ← Swirl.inner_eq_dotProduct I I] at hq
  rw [kinetic, velocity, vorticity, spin, norm_add_sq_real]
  simp only [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    Cutoff.t_pair hd hs hr, ho, hq, mul_zero, add_zero]
  field_simp
  ring

end Vortex.ClassicalHill
end
