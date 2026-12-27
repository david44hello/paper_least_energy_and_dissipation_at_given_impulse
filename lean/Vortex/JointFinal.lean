-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Joint
public import Vortex.LocalExact
public import Vortex.BallMass
public import Vortex.FreeSharp

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix
open scoped InnerProductSpace

namespace Vortex.Cutoff

variable {D : Region} (η : Cutoff D) {ρ μ : ℝ}

private theorem symmetric_blocks {M : Matrix Six Six ℝ} (hM : M.PosDef) :
    fromBlocks (M.submatrix Sum.inl Sum.inl) (M.submatrix Sum.inl Sum.inr)
      (M.submatrix Sum.inl Sum.inr)ᵀ (M.submatrix Sum.inr Sum.inr) = M := by
  have ht : Mᴴ = M := hM.isHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at ht
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · have he := congrArg (fun N : Matrix Six Six ℝ => N (.inr i) (.inl j)) ht
    exact he
  · rfl

/-- The virtual mass determines a positive rotational Schur complement
and the exact excess over the translational energy floor. -/
theorem virtual_schur (o : X) (hρ : 0 < ρ) (I L : Axis → ℝ) :
    let M := η.virtual o ρ
    let A := M.submatrix Sum.inl Sum.inl
    let B := M.submatrix Sum.inl Sum.inr
    let S := M.submatrix Sum.inr Sum.inr - Bᵀ * A⁻¹ * B
    let z := L - Bᵀ *ᵥ (A⁻¹ *ᵥ I)
    let p := Sum.elim I L
    A.PosDef ∧ S.PosDef ∧
    form M p / 2 = form A I / 2 + form S z / 2 ∧
    form A I / 2 ≤ form M p / 2 ∧
    (form A I / 2 < form M p / 2 ↔ z ≠ 0) := by
  intro M A B S z p
  have hb : fromBlocks A B Bᵀ (M.submatrix Sum.inr Sum.inr) = M :=
    symmetric_blocks (η.positive o hρ)
  have h := schur_penalty A B (M.submatrix Sum.inr Sum.inr)
    (by rw [hb]; exact η.positive o hρ) I L
  dsimp only at h
  rw [hb] at h
  obtain ⟨hA, hS, he, hle, hlt⟩ := h
  change form M p = form A I + form S z at he
  exact ⟨hA, hS, by rw [he, add_div],
    div_le_div_of_nonneg_right hle (by norm_num),
    (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).trans hlt⟩

theorem schur_energy (hex : D.NoPeriods) (o : X) (hρ : 0 < ρ)
    {u : Flow} (hu : u ∈ admissible D.set) {I L : Axis → ℝ}
    (hp : η.impulse o ρ u = Sum.elim I L) :
    let M := η.virtual o ρ
    let A := M.submatrix Sum.inl Sum.inl
    let B := M.submatrix Sum.inl Sum.inr
    let S := M.submatrix Sum.inr Sum.inr - Bᵀ * A⁻¹ * B
    let z := L - Bᵀ *ᵥ (A⁻¹ *ᵥ I)
    let E := form A I / 2 + form S z / 2
    E ≤ kinetic ρ u ∧
      (kinetic ρ u = E ↔ u = synth (D.kirchhoff (η.tests o))
        (M⁻¹ *ᵥ Sum.elim I L)) := by
  have h := (η.theorem_one Solenoidal.div_curl hex o hρ
    (Sum.elim I L)).2.2.2.2.2.1 u hu hp
  rw [(η.virtual_schur o hρ I L).2.2.1] at h
  exact h

theorem coupled_blocks (o : X) :
    let G := η.coupled o
    let B := G.submatrix Sum.inl Sum.inr
    G.PosDef ∧ fromBlocks (η.inertia o) B Bᵀ (G.submatrix Sum.inr Sum.inr) = G := by
  have h : (η.coupled o).PosDef :=
    posDef_gram_of_linearIndependent (Region.modes_independent D.local_exact
      (η.mode_agrees o))
  exact ⟨h, symmetric_blocks h⟩

/-- Strict improvement concerns the impulse branch before taking the
maximum with the helicity bound. -/
theorem joint_improvement (o : X) (hρ : 0 < ρ) (hμ : 0 < μ) (I L : Axis → ℝ) :
    let M := η.virtual o ρ
    let J := η.inertia o
    let G := η.coupled o
    let B := G.submatrix Sum.inl Sum.inr
    let p := Sum.elim I L
    let q := Sum.elim ((2 / ρ) • I) ((3 / ρ) • L)
    let a := 2 * μ / ρ^2 * form M p * form J I
    let b := μ / 2 * form M p * form G q
    a ≤ b ∧ (a < b ↔ (3 / ρ) • L ≠ Bᵀ *ᵥ (J⁻¹ *ᵥ ((2 / ρ) • I))) := by
  intro M J G B p q a b
  have hb : fromBlocks J B Bᵀ (G.submatrix Sum.inr Sum.inr) = G :=
    (η.coupled_blocks o).2
  have hg : (fromBlocks J B Bᵀ (G.submatrix Sum.inr Sum.inr)).PosDef := by
    rw [hb]
    exact (η.coupled_blocks o).1
  have h := Helicity.coupled_vs_linear hρ hμ (η.positive o hρ) hg I L
  dsimp only at h
  rw [hb] at h
  exact h

variable {o : X} {R : ℝ}

private theorem radius_pos (he : D.set = Metric.ball o R) : 0 < R := by
  obtain ⟨x, hx⟩ := D.nonempty
  rw [he, Metric.mem_ball] at hx
  exact lt_of_le_of_lt dist_nonneg hx

theorem ball_joint_strict (he : D.set = Metric.ball o R) (hg : Region.BallGreen o R)
    (hρ : 0 < ρ) (hμ : 0 < μ) (I L : Axis → ℝ) :
    let m := form (η.virtual o ρ) (Sum.elim I L)
    let q := Sum.elim ((2 / ρ) • I) ((3 / ρ) • L)
    2 * μ / ρ^2 * m * form (η.inertia o) I <
      μ / 2 * m * form (η.coupled o) q ↔ L ≠ 0 := by
  have hz : ((η.coupled o).submatrix Sum.inl Sum.inr)ᵀ = 0 :=
    congrArg (fun G : Matrix Six Six ℝ => (G.submatrix Sum.inl Sum.inr)ᵀ)
      (η.ball_gram he (radius_pos he) hg)
  have h := (η.joint_improvement o hρ hμ I L).2
  rw [hz, Matrix.zero_mulVec] at h
  exact h.trans (not_congr (smul_eq_zero_iff_right (by positivity : (3 : ℝ) / ρ ≠ 0)))

variable {u w : Flow} {I L : Axis → ℝ}

/-- Both dissipation factors follow directly from the projected moments
of the given vorticity. -/
private theorem joint_of_energy (hρ : 0 < ρ) (hμ : 0 < μ)
    (hu : HasVorticity u w) (hw : w ∈ D.inside)
    (hp : η.impulse o ρ u = Sum.elim I L) {E : ℝ} (hE : E ≤ kinetic ρ u) :
    let q := Sum.elim ((2 / ρ) • I) ((3 / ρ) • L)
    let H := ρ * μ / 2 * |helicity u w|^2
    let K := kinetic ρ u * dissipation μ w
    max (E * (4 * μ / ρ^2 * form (η.inertia o) I)) H ≤ K ∧
    max (E * (μ * form (η.coupled o) q)) H ≤ K := by
  intro q H K
  have bound {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Flow} {p : ι → ℝ}
      (hi : LinearIndependent ℝ (project D.inside v)) (hm : moments 1 v w = p) :
      max (E * (μ * form (D.inertia v) p)) H ≤ K := by
    have hg : (D.inertia v).PosDef := posDef_gram_of_linearIndependent hi
    have hf : form (D.inertia v) p ≤ ‖w‖^2 := by
      simpa only [Region.inertia, tensor, one_smul, one_mul] using
        (minimum one_pos (tensor_pos one_pos hi) ((proj_moments hw 1 v).trans hm)).1
    exact max_le (mul_le_mul hE (mul_le_mul_of_nonneg_left hf hμ.le)
      (mul_nonneg hμ.le (Helicity.form_nonneg hg p)) (by unfold kinetic; positivity))
      (Helicity.helicity_bound hρ hμ u w)
  have hI : moments 1 (η.rotations o) w = (2 / ρ) • I := by
    apply (Region.impulse_iff hρ (η.rotations o) w I).mp
    rw [← η.linear_part hu hw, hp]
    rfl
  have hq : moments 1 (η.modeTests o) w = q := by
    funext i
    have hi := congrFun hp i
    rw [η.impulse_vorticity hu hw] at hi
    rcases i with i | i <;> simp [scale, q] at hi ⊢ <;> field_simp at hi ⊢ <;> linarith
  have h := bound (Region.rot_independent D.local_exact (η.linear_agrees o)) hI
  rw [form_smul, ← mul_assoc μ, show μ * (2 / ρ)^2 = 4 * μ / ρ^2 by ring] at h
  exact ⟨h, bound (Region.modes_independent D.local_exact (η.mode_agrees o)) hq⟩

theorem joint_coupled (hex : D.NoPeriods) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hu : HasVorticity u w) (hw : w ∈ D.inside)
    (hp : η.impulse o ρ u = Sum.elim I L) :
    let E := form (η.virtual o ρ) (Sum.elim I L) / 2
    let q := Sum.elim ((2 / ρ) • I) ((3 / ρ) • L)
    let H := ρ * μ / 2 * |helicity u w|^2
    let K := kinetic ρ u * dissipation μ w
    max (E * (4 * μ / ρ^2 * form (η.inertia o) I)) H ≤ K ∧
    max (E * (μ * form (η.coupled o) q)) H ≤ K := by
  have h := (η.theorem_one Solenoidal.div_curl hex o hρ
    (Sum.elim I L)).2.2.2.2.2.1 u (confined_admissible hu hw) hp
  exact η.joint_of_energy hρ hμ hu hw hp h.1

theorem ball_joint (he : D.set = Metric.ball o R) (hg : Region.BallGreen o R)
    (hd : MeasureCurl.CompactDensity) (hs : MeasureCurl.ScalarDensity)
    (hex : D.NoPeriods) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hu : HasVorticity u w) (hw : w ∈ D.inside) {I L : X}
    (hp : η.impulse o ρ u = Sum.elim I.ofLp L.ofLp) :
    let E := ‖I‖^2 / (4*π*ρ*R^3) + 15*‖L‖^2 / (16*π*ρ*R^5)
    let F := 15*μ*‖I‖^2 / (2*π*ρ^2*R^5) + 525*μ*‖L‖^2 / (8*π*ρ^2*R^7)
    max (E * F) (ρ * μ / 2 * |helicity u w|^2) ≤ kinetic ρ u * dissipation μ w := by
  have hr := radius_pos he
  have h := (η.joint_coupled hex hρ hμ hu hw hp).2
  rw [η.sphere_mass he hd hs hr hg ρ, BlockValues.kinetic_form ρ R hρ hr,
    η.ball_gram he hr hg, BlockValues.coupled_viscous_form ρ μ R hρ hμ hr,
    Swirl.dotProduct_self_eq_norm_sq I, Swirl.dotProduct_self_eq_norm_sq L] at h
  exact h

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {P : Flow →ₗ[ℝ] (κ → ℝ)} {e : κ → Flow}

/-- Theorem 2 shifts the impulse in the energy factor alone. -/
theorem joint_circulation (hex : D.ExactPeriods P)
    (he : ∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1)
    (hρ : 0 < ρ) (hμ : 0 < μ) (hu : HasVorticity u w) (hw : w ∈ D.inside)
    (hp : η.impulse o ρ u = Sum.elim I L) :
    let C : Matrix Six κ ℝ := Matrix.of fun i j => η.impulse o ρ (e j) i
    let a := P u
    let d := Sum.elim I L - C *ᵥ a
    let E := ρ / 2 * (a ⬝ᵥ (gram ℝ e *ᵥ a)) + form (η.virtual o ρ) d / 2
    let q := Sum.elim ((2 / ρ) • I) ((3 / ρ) • L)
    let H := ρ * μ / 2 * |helicity u w|^2
    let K := kinetic ρ u * dissipation μ w
    max (E * (4 * μ / ρ^2 * form (η.inertia o) I)) H ≤ K ∧
    max (E * (μ * form (η.coupled o) q)) H ≤ K := by
  obtain ⟨_, _, _, _, hmin⟩ :=
    η.theorem_two Solenoidal.div_curl hex he o hρ (Sum.elim I L) (P u)
  exact η.joint_of_energy hρ hμ hu hw hp
    (hmin u (confined_admissible hu hw) rfl hp).1

theorem joint_free_circulation (hex : D.ExactPeriods P)
    (he : ∀ k, e k ∈ D.harmonic ∧ P (e k) = Pi.single k 1)
    (hρ : 0 < ρ) (hμ : 0 < μ) (hu : HasVorticity u w) (hw : w ∈ D.inside)
    (hp : η.impulse o ρ u = Sum.elim I L) :
    let C : Matrix Six κ ℝ := Matrix.of fun i j => η.impulse o ρ (e j) i
    let M := FreePeriods.effectiveMass ρ (η.virtual o ρ) C (gram ℝ e)
    let E := form M (Sum.elim I L) / 2
    let q := Sum.elim ((2 / ρ) • I) ((3 / ρ) • L)
    let H := ρ * μ / 2 * |helicity u w|^2
    let K := kinetic ρ u * dissipation μ w
    max (E * (4 * μ / ρ^2 * form (η.inertia o) I)) H ≤ K ∧
    max (E * (μ * form (η.coupled o) q)) H ≤ K := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hmin⟩ :=
    η.free_circulation hex he o hρ (Sum.elim I L)
  exact η.joint_of_energy hρ hμ hu hw hp
    (hmin u (confined_admissible hu hw) hp).1

end Vortex.Cutoff
end
