-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.SheetEnergy
public import Vortex.Energy
public import Vortex.Hill

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Metric MeasureCurl Truncated SheetDecay SphereTest Solenoidal

namespace Cutoff
variable {D : Region} (η : Cutoff D) {o : X} {R : ℝ}

theorem sheet_potential (he : D.set = ball o R) (hd : CompactDensity) (hs : ScalarDensity)
    (hr : 0 < R) (b : X) : field hr o b ∈ D.potential := by
  refine ⟨(sheet_duality hd hr o b).1,(Submodule.mem_orthogonal _ _).mpr ?_⟩
  intro w hw
  have ha : agrees D.set w 0 := hw.2
  have hz : ⇑w =ᵐ[volume.restrict (ball o R)] (0 : X → X) := by
    rw [← he]
    exact (ae_restrict_iff' D.isOpen.measurableSet).2 ha
  rw [volume_pair hs hr b o (patched_memLp hr b) hw.1 (representative hr o b),
    integral_congr_ae hz]
  simp

theorem lift_translation (he : D.set = ball o R) (hd : CompactDensity)
    (hs : ScalarDensity) (hr : 0 < R) (i : Axis) :
    D.kirchhoff (η.tests o) (.inl i) = field hr o (unitVec i) := by
  apply D.potential_unique (D.lift_mem (η.test_sol div_curl o _))
    (sheet_potential he hd hs hr _) (D.lift_agrees (η.test_agrees o _))
  filter_upwards [representative hr o (unitVec i)] with x hx h
  rw [he,mem_ball,dist_eq_norm] at h
  rw [hx,sheet,ite_eq_left h]
  rfl

theorem lift_rotation (he : D.set = ball o R) (hg : Region.BallGreen o R) (i : Axis) :
    D.kirchhoff (η.tests o) (.inr i) = η.rotations o i := by
  have hi : η.rotations o i ∈ D.inside := by
    rw [← η.ball_rot he hg]
    exact proj_mem _ _ _
  have hp : η.rotations o i ∈ D.potential :=
    ⟨hi.1, (Submodule.mem_orthogonal _ _).mpr
      (fun _ hw => disjoint_inner hw.2 hi.2)⟩
  exact D.potential_unique (D.lift_mem (η.test_sol div_curl o _)) hp
    (D.lift_agrees (η.test_agrees o _)) (η.linear_agrees o i)

theorem t_pair (hd : CompactDensity) (hs : ScalarDensity) (hr : 0 < R) (o a b : X) :
    ⟪field hr o a,field hr o b⟫_ℝ = 2*π*R^3 * ⟪a,b⟫_ℝ := by
  rw [volume_pair hs hr b o (patched_memLp hr b) (sheet_duality hd hr o a).1
    (representative hr o b), field_integral, real_inner_smul_right, real_inner_comm a b]
  ring

theorem rt_pair (he : D.set = ball o R) (hs : ScalarDensity)
    (hr : 0 < R) (hg : Region.BallGreen o R) (i j : Axis) :
    ⟪η.rotations o i,field hr o (unitVec j)⟫_ℝ = 0 := by
  have hi : η.rotations o i ∈ D.inside := by
    rw [← η.ball_rot he hg]
    exact proj_mem _ _ _
  have hv : ⇑(η.rotations o i) =ᵐ[volume.restrict (ball o R)]
      fun x => cross (unitVec i) (x-o) := by
    rw [← he]
    exact (ae_restrict_iff' D.isOpen.measurableSet).mpr (η.linear_agrees o i)
  rw [volume_pair hs hr _ o (patched_memLp hr _) hi.1 (representative hr o _),
    ← integral_inner (integrableOn_Lp_of_measure_ne_top _ (by norm_num) measure_ball_lt_top.ne)]
  suffices (∫ x in ball o R, ⟪unitVec j, η.rotations o i x⟫_ℝ) = 0 by rw [this, mul_zero]
  refine (integral_congr_ae (g := fun x => ⟪unitVec j,cross (unitVec i) (x-o)⟫_ℝ) ?_).trans
    (Ball.parity o R (fun x => ⟪unitVec j, cross (unitVec i) x⟫_ℝ) ?_)
  · filter_upwards [hv] with x hx
    rw [hx]
  · intro x
    simp only [← CurlTests.crossB_apply, map_neg, inner_neg_right]

/-- Both virtual-inertia blocks are determined by the explicit exterior
potential and the interior rotational integral. -/
theorem sphere_mass (he : D.set = ball o R) (hd : CompactDensity)
    (hs : ScalarDensity) (hr : 0 < R) (hg : Region.BallGreen o R) (ρ : ℝ) :
    η.virtual o ρ = BlockValues.diag (2*π*ρ*R^3) (8*π*ρ*R^5/15) := by
  ext i j
  change ρ * ⟪D.kirchhoff (η.tests o) i,D.kirchhoff (η.tests o) j⟫_ℝ = _
  rcases i with i | i <;> rcases j with j | j
  · rw [η.lift_translation he hd hs hr, η.lift_translation he hd hs hr,
      t_pair hd hs hr, unit_inner]
    simp [BlockValues.diag, Matrix.one_apply, CurlTests.unit_coord, eq_comm]
    split <;> ring
  · rw [η.lift_translation he hd hs hr, η.lift_rotation he hg, real_inner_comm,
      η.rt_pair he hs hr hg, mul_zero]
    rfl
  · rw [η.lift_rotation he hg, η.lift_translation he hd hs hr, η.rt_pair he hs hr hg, mul_zero]
    rfl
  · rw [η.lift_rotation he hg, η.lift_rotation he hg, ← η.ball_rot he hg i, ← η.ball_rot he hg j]
    change ρ * η.inertia o i j = _
    rw [η.ball_inertia he hr hg]
    simp [BlockValues.diag, Matrix.one_apply]
    split <;> ring

end Cutoff

end Vortex
end
