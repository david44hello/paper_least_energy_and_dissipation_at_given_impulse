-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Disk
public import Vortex.DiskSupport
public import Vortex.ImpulseLaw

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open Metric
namespace Disk

def disk (R : ℝ) := {x : X | ‖x‖ ≤ R ∧ x 2 = 0}

theorem closed_disk (R : ℝ) : IsClosed (disk R) := by
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)

def ell (n : ℕ) (x : X) := ‖x‖^2 + n * (x 2)^2

theorem ell_cont (n : ℕ) : Continuous (ell n) := by unfold ell; fun_prop

/-- Oblate ellipsoids with axial semiaxis R divided by the square root of n+1. -/
def oblate (R : ℝ) (hR : 0 < R) (n : ℕ) : Region where
  set := {x | ell n x < R^2}
  isOpen := isOpen_lt (ell_cont n) continuous_const
  nonempty := ⟨0, by simp [ell, sq_pos_of_pos hR]⟩
  bounded := by
    apply (isBounded_ball (x := (0:X)) (r := R)).subset
    intro x hx
    change ‖x‖^2 + n * (x 2)^2 < R^2 at hx
    rw [mem_ball, dist_zero_right]
    nlinarith [show 0 ≤ (n:ℝ) * (x 2)^2 by positivity]

theorem nested {R : ℝ} (hr : 0 < R) : Antitone (fun n => (oblate R hr n).set) := by
  intro n m h x hx
  change ‖x‖^2 + m * (x 2)^2 < R^2 at hx
  exact lt_of_le_of_lt (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (sq_nonneg (x 2))) _) hx

theorem limit_set {R : ℝ} (hr : 0 < R) :
    (⋂ n, closure (oblate R hr n).set) = disk R := by
  ext x
  rw [Set.mem_iInter]
  constructor
  · intro h
    have he (n : ℕ) : ell n x ≤ R^2 :=
      closure_minimal (fun y hy => le_of_lt (show ell n y < R^2 from hy))
        (isClosed_le (ell_cont n) continuous_const) (h n)
    have hz := he 0
    simp [ell] at hz
    refine ⟨by nlinarith, ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt (R^2 / (x 2)^2)
    have he' := he n
    rw [div_lt_iff₀ (sq_pos_of_ne_zero hne)] at hn
    unfold ell at he'
    nlinarith [sq_nonneg ‖x‖]
  · rintro ⟨hx,hz⟩ n
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
      have hcont : Continuous (fun t : ℝ => t • x) := by fun_prop
      exact (hcont.tendsto' 1 x (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t h1 h0
    change 0 < t at h0
    change t < 1 at h1
    have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (le_of_lt h0))
      (mul_lt_of_lt_one_left hr h1)
    change ell n (t • x) < R^2
    simp [ell, norm_smul, hz, Real.norm_eq_abs, abs_of_pos h0]
    nlinarith [show 0 ≤ t * ‖x‖ from mul_nonneg (le_of_lt h0) (norm_nonneg _)]

theorem axial_sheet {R ρ : ℝ} (hr : 0 < R) (hρ : 0 < ρ)
    (hc : DivCurl) (hex : ∀ n, (oblate R hr n).NoPeriods)
    (η : Cutoff (oblate R hr 0))
    (hLamb : Tendsto (fun n => ρ * ‖(oblate R hr n).lift (η.tests 0 (.inl 2))‖^2)
      atTop (𝓝 (8/3 * ρ * R^3))) :
    let I := fun u => η.impulse 0 ρ u (.inl 2)
    ∃ v ∈ admissible (disk R), ρ * ‖v‖^2 = 8/3 * ρ * R^3 ∧
      (∀ u ∈ admissible (disk R),
        3 * (I u)^2 / (16*ρ*R^3) ≤ kinetic ρ u ∧
        (3 * (I u)^2 / (16*ρ*R^3) = kinetic ρ u ↔
          u = (3 * I u / (8*ρ*R^3)) • v)) ∧
      ∀ p : ℝ, let w := (3*p/(8*ρ*R^3)) • v
               w ∈ admissible (disk R) ∧ I w = p ∧ 3*p^2/(16*ρ*R^3) = kinetic ρ w := by
  let K := fun n => (oblate R hr n).potential
  let b := fun n => (oblate R hr n).lift (η.tests 0 (.inl 2))
  let I := fun u => η.impulse 0 ρ u (.inl 2)
  have hK : Antitone K := fun _ _ h => Region.potential_mono (nested hr h)
  have hb (n : ℕ) : b n ∈ K n := (oblate R hr n).lift_mem (η.test_sol hc 0 _)
  have hinner (n m : ℕ) (h : n ≤ m) : ⟪b n, b m⟫_ℝ = ‖b m‖^2 := by
    have hl := (oblate R hr n).lift_inner (hK h (hb m)) (η.tests 0 (.inl 2))
    exact hl.trans (((oblate R hr m).lift_inner (hb m) _).symm.trans
      (real_inner_self_eq_norm_sq _))
  have hcl (n : ℕ) : IsClosed (K n : Set Flow) :=
    (Submodule.isClosed_orthogonal gradients).inter (Submodule.isClosed_orthogonal _)
  have himp (u : Flow) (hu : u ∈ (⨅ n, K n)) (n : ℕ) :
      ρ * ⟪b n,u⟫_ℝ = I u := by
    unfold I b
    rw [Region.lift_inner _ ((Submodule.mem_iInf _).mp hu n), η.impulse_eq]
    rfl
  have H := disk_bound_and_sharpness hρ hr hinner hLamb hK hcl hb himp
  have hs : (⨅ n, K n) = admissible (disk R) := DiskSupport.disk_space
    (oblate R hr) (nested hr) _ (closed_disk _) (limit_set hr) hex hc
  rw [hs] at H
  obtain ⟨v,_,hv,hm,he,ha⟩ := H
  exact ⟨v,hv,hm,fun u hu => (he u hu).2,ha⟩

end Disk

end Vortex
end
