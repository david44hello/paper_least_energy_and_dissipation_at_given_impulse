-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.RotationSol
public import Vortex.Witnesses
public import Vortex.Symmetry
public import Vortex.VelocityGradient
public import Vortex.WeakCurl

@[expose] public section
noncomputable section
open MeasureTheory Real Matrix Metric
open scoped InnerProductSpace

namespace Vortex.Cutoff
variable {D : Region} (η : Cutoff D) {o : X} {R ρ μ : ℝ}

private theorem ball_mode (he : D.set = ball o R) (hr : 0 < R) (i : Axis) :
    project D.inside (η.rotations o) i = η.rotations o i ∧
    ⇑(η.rotations o i) =ᵐ[volume] (ball o R).indicator (fun x => cross (unitVec i) (x-o)) := by
  have hrep : ⇑(η.rotations o i) =ᵐ[volume]
      (ball o R).indicator (fun x => cross (unitVec i) (x-o)) := by
    rw [← he]
    exact η.mode_rep o (.inl i)
  exact ⟨Submodule.starProjection_eq_self_iff.mpr
    ⟨Ball.rotation_sol hr o _ hrep,η.mode_supported _ _⟩,hrep⟩

/-- Inertia for a ball from the solenoidal rotations alone. -/
theorem rotational_inertia (he : D.set = ball o R) (hr : 0 < R) :
    η.inertia o = (8*π*R^5/15) • (1 : Matrix Axis Axis ℝ) := by
  ext i j
  change ⟪project D.inside (η.rotations o) i, project D.inside (η.rotations o) j⟫_ℝ = _
  rw [(η.ball_mode he hr i).1, (η.ball_mode he hr j).1,
    Ball.cutoff_pair measurableSet_ball (η.ball_mode he hr i).2 (η.ball_mode he hr j).2,
    Ball.rotation_pair o _ _ hr, unit_inner]
  simp [Matrix.one_apply,CurlTests.unit_coord,eq_comm]

/-- Sharp minimum for confined solenoidal vorticity, without an inversion
or boundary integration hypothesis. -/
theorem hill_vorticity (he : D.set = ball o R) (hr : 0 < R)
    (hρ : 0 < ρ) (hμ : 0 < μ) (I : Axis → ℝ) :
    let P := Region.linearImpulse ρ (η.rotations o)
    let B := 15*μ*(I ⬝ᵥ I)/(2*π*ρ^2*R^5)
    let H := (ball o R).indicator (hillVorticity R ρ o I)
    (∃ z ∈ D.inside, P z = I ∧ ⇑z =ᵐ[volume] H ∧ dissipation μ z = B) ∧
    ∀ w ∈ D.inside, P w = I → B ≤ dissipation μ w ∧
      (dissipation μ w = B ↔ ⇑w =ᵐ[volume] H) := by
  have hi := η.rotational_inertia he hr
  have hm := η.linear_vorticity o hρ hμ I
  dsimp only at hm
  have hB : 4*μ/ρ^2 * form (η.inertia o) I = 15*μ*(I ⬝ᵥ I)/(2*π*ρ^2*R^5) := by
    rw [hi,form,scalar_solve _ (by positivity),dotProduct_smul,smul_eq_mul]
    field_simp
    ring
  rw [hB] at hm
  obtain ⟨_,hw,hp,hc,hmin⟩ := hm
  have hrot : project D.inside (η.rotations o) = η.rotations o :=
    funext fun i => (η.ball_mode he hr i).1
  have hz : (2/ρ) • D.optimum (η.rotations o) I =
      (15/(4*π*ρ*R^5)) • synth (η.rotations o) I := by
    unfold inertia at hi
    rw [Region.optimum,hi,scalar_solve _ (by positivity),hrot]
    have ha : 2/ρ * (8*π*R^5/15)⁻¹ = 15/(4*π*ρ*R^5) := by field_simp; norm_num
    rw [← ha, ← smul_smul]
    simp [synth,Finset.smul_sum,smul_smul]
  have hrep : ⇑((2/ρ) • D.optimum (η.rotations o) I) =ᵐ[volume]
      (ball o R).indicator (hillVorticity R ρ o I) := by
    rw [hz,← he]
    filter_upwards [η.synth_rot_rep o I,
      Lp.coeFn_smul (15/(4*π*ρ*R^5)) (synth (η.rotations o) I)] with x hx h
    rw [h,Pi.smul_apply,hx]
    by_cases hx' : x ∈ D.set <;> simp [hx',hillVorticity]
  refine ⟨⟨_,hw,hp,hrep,hc⟩,fun w hw' hi' => ?_⟩
  obtain ⟨hl,heq⟩ := hmin w hw' hi'
  exact ⟨hl,heq.trans ⟨fun h => h.symm ▸ hrep,fun h => Lp.ext (h.trans hrep.symm)⟩⟩

/-- Direct strain bound and equality criterion for every solenoidal H¹
velocity with its gradient, prescribed impulse and ball-confined weak curl. -/
theorem sharp_strain (he : D.set = ball o R) (hr : 0 < R)
    (hρ : 0 < ρ) (hμ : 0 < μ) {u w : Flow} {G : Strain.DerivTensor}
    (hG : Strain.VelocityGradient u G) (hu : HasVorticity u w) (ha : u ∈ admissible D.set)
    (I : X) (hi : η.impulse o ρ u ∘ Sum.inl = I.ofLp) :
    let B := 15*μ*‖I‖^2/(2*π*ρ^2*R^5)
    B ≤ Strain.strainCost μ G ∧ (Strain.strainCost μ G = B ↔
      ⇑w =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I.ofLp)) := by
  have hn : volume (frontier D.set) = 0 := by
    rw [he,frontier_ball o hr.ne']
    exact Measure.addHaar_sphere_of_ne_zero (volume : Measure X) o hr.ne'
  have hw := hu.mem_inside_of_admissible (D := D) ha hn
  have hp := (η.linear_part hu hw o ρ).symm.trans hi
  have h := (η.hill_vorticity he hr hρ hμ I.ofLp).2 w hw hp
  dsimp only
  rw [hG.strainCost_eq_dissipation hu μ]
  rwa [Swirl.dotProduct_self_eq_norm_sq] at h

end Vortex.Cutoff
end
