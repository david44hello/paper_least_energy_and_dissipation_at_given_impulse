-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Fields

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Disk

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ρ R : ℝ} {b : ℕ → H} {u v : H}
variable {K : ℕ → Submodule ℝ H} {I : H → ℝ}

theorem norm_sub_sq_eq_abs_sub
    (hinner : ∀ n m : ℕ, n ≤ m → ⟪b n, b m⟫_ℝ = ‖b m‖ ^ 2)
    (n m : ℕ) :
    ‖b n - b m‖ ^ 2 = |‖b n‖ ^ 2 - ‖b m‖ ^ 2| := by
  have aux (i j : ℕ) (hij : i ≤ j) :
      ‖b i - b j‖ ^ 2 = ‖b i‖ ^ 2 - ‖b j‖ ^ 2 := by
    rw [norm_sub_sq_real, hinner i j hij]
    ring
  rw [← abs_of_nonneg (sq_nonneg ‖b n - b m‖)]
  rcases le_total n m with h | h
  · rw [aux n m h]
  · rw [norm_sub_rev, aux m n h, abs_sub_comm]

theorem nested_cauchy {L : ℝ} (hρ : 0 < ρ)
    (hinner : ∀ n m : ℕ, n ≤ m → ⟪b n, b m⟫_ℝ = ‖b m‖ ^ 2)
    (hlim : Tendsto (fun n => ρ * ‖b n‖ ^ 2) atTop (𝓝 L)) :
    CauchySeq b := by
  have hs : CauchySeq (fun n => ‖b n‖ ^ 2) := by
    simpa only [mul_div_cancel_left₀ _ hρ.ne'] using (hlim.div_const ρ).cauchySeq
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn m hm => ?_⟩
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg (b n - b m)) hε.le,
    norm_sub_sq_eq_abs_sub hinner n m, ← Real.dist_eq]
  exact hN n hn m hm

theorem exists_limit [CompleteSpace H] {L : ℝ} (hρ : 0 < ρ)
    (hinner : ∀ n m : ℕ, n ≤ m → ⟪b n, b m⟫_ℝ = ‖b m‖ ^ 2)
    (hlim : Tendsto (fun n => ρ * ‖b n‖ ^ 2) atTop (𝓝 L)) :
    ∃ v : H, Tendsto b atTop (𝓝 v) ∧ ρ * ‖v‖ ^ 2 = L := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (nested_cauchy hρ hinner hlim)
  exact ⟨v, hv, tendsto_nhds_unique ((hv.norm.pow 2).const_mul ρ) hlim⟩

theorem limit_mem_iInf (hK : Antitone K)
    (hclosed : ∀ n, IsClosed (K n : Set H))
    (hb : ∀ n, b n ∈ K n) (hv : Tendsto b atTop (𝓝 v)) :
    v ∈ (⨅ n, K n) := by
  refine (Submodule.mem_iInf K).mpr fun n => ?_
  apply (hclosed n).mem_of_tendsto hv
  exact (eventually_ge_atTop n).mono fun m hnm => hK hnm (hb m)

theorem impulse_of_tendsto {p : ℝ} (hv : Tendsto b atTop (𝓝 v))
    (hp : ∀ n, ρ * ⟪b n, u⟫_ℝ = p) :
    p = ρ * ⟪v, u⟫_ℝ := by
  have h : Tendsto (fun n => ⟪b n, u⟫_ℝ) atTop (𝓝 ⟪v, u⟫_ℝ) :=
    hv.inner tendsto_const_nhds
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (h.const_mul ρ)
    (Eventually.of_forall fun n => (hp n).symm)

omit [InnerProductSpace ℝ H] in
theorem scaled_mass (hρ : 0 < ρ) (hR : 0 < R)
    (hmass : ρ * ‖v‖ ^ 2 = 8 / 3 * ρ * R ^ 3) (p : ℝ) :
    (3 * p / (8 * ρ * R ^ 3)) * (ρ * ‖v‖ ^ 2) = p := by
  have hd : (8 : ℝ) * ρ * R ^ 3 ≠ 0 := by positivity
  rw [hmass, div_mul_eq_mul_div₀, div_eq_iff hd]
  ring

theorem energy_sub_smul (ρ c : ℝ) (u v : H) :
    ρ / 2 * ‖u - c • v‖ ^ 2 =
      ρ / 2 * ‖u‖ ^ 2 - c * (ρ * ⟪v, u⟫_ℝ) +
        c / 2 * (c * (ρ * ‖v‖ ^ 2)) := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v u,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem energy_gap {p : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hmass : ρ * ‖v‖ ^ 2 = 8 / 3 * ρ * R ^ 3)
    (hp : p = ρ * ⟪v, u⟫_ℝ) :
    ρ / 2 * ‖u‖ ^ 2 - 3 * p ^ 2 / (16 * ρ * R ^ 3) =
      ρ / 2 * ‖u - (3 * p / (8 * ρ * R ^ 3)) • v‖ ^ 2 := by
  rw [energy_sub_smul, ← hp, scaled_mass hρ hR hmass p]
  ring

theorem disk_bound {p : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hmass : ρ * ‖v‖ ^ 2 = 8 / 3 * ρ * R ^ 3)
    (hp : p = ρ * ⟪v, u⟫_ℝ) :
    3 * p ^ 2 / (16 * ρ * R ^ 3) ≤ ρ / 2 * ‖u‖ ^ 2 := by
  rw [← sub_nonneg, energy_gap hρ hR hmass hp]
  exact mul_nonneg (half_pos hρ).le (sq_nonneg _)

theorem disk_eq_iff {p : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hmass : ρ * ‖v‖ ^ 2 = 8 / 3 * ρ * R ^ 3)
    (hp : p = ρ * ⟪v, u⟫_ℝ) :
    3 * p ^ 2 / (16 * ρ * R ^ 3) = ρ / 2 * ‖u‖ ^ 2 ↔
      u = (3 * p / (8 * ρ * R ^ 3)) • v := by
  rw [eq_comm, ← sub_eq_zero, energy_gap hρ hR hmass hp,
    mul_eq_zero_iff_left (half_pos hρ).ne', sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]

theorem disk_sharpness {S : Submodule ℝ H} (hρ : 0 < ρ) (hR : 0 < R)
    (hmass : ρ * ‖v‖ ^ 2 = 8 / 3 * ρ * R ^ 3)
    (hv : v ∈ S) (hI : ∀ u ∈ S, I u = ρ * ⟪v, u⟫_ℝ) (p : ℝ) :
    let w := (3 * p / (8 * ρ * R ^ 3)) • v
    w ∈ S ∧ I w = p ∧
      3 * p ^ 2 / (16 * ρ * R ^ 3) = ρ / 2 * ‖w‖ ^ 2 := by
  let c := 3 * p / (8 * ρ * R ^ 3)
  have hw := S.smul_mem c hv
  have hp : p = ρ * ⟪v, c • v⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_left_comm ρ]
    exact (scaled_mass hρ hR hmass p).symm
  exact ⟨hw, (hI _ hw).trans hp.symm, (disk_eq_iff hρ hR hmass hp).mpr rfl⟩

theorem disk_bound_and_sharpness [CompleteSpace H]
    (hρ : 0 < ρ) (hR : 0 < R)
    (hinner : ∀ n m : ℕ, n ≤ m → ⟪b n, b m⟫_ℝ = ‖b m‖ ^ 2)
    (hlim : Tendsto (fun n => ρ * ‖b n‖ ^ 2) atTop (𝓝 (8 / 3 * ρ * R ^ 3)))
    (hK : Antitone K) (hclosed : ∀ n, IsClosed (K n : Set H))
    (hb : ∀ n, b n ∈ K n)
    (hI : ∀ u ∈ (⨅ n, K n), ∀ n, ρ * ⟪b n, u⟫_ℝ = I u) :
    ∃ v : H, Tendsto b atTop (𝓝 v) ∧ v ∈ (⨅ n, K n) ∧
      ρ * ‖v‖ ^ 2 = 8 / 3 * ρ * R ^ 3 ∧
      (∀ u ∈ (⨅ n, K n), I u = ρ * ⟪v, u⟫_ℝ ∧
        3 * (I u) ^ 2 / (16 * ρ * R ^ 3) ≤ ρ / 2 * ‖u‖ ^ 2 ∧
        (3 * (I u) ^ 2 / (16 * ρ * R ^ 3) = ρ / 2 * ‖u‖ ^ 2 ↔
          u = (3 * I u / (8 * ρ * R ^ 3)) • v)) ∧
      ∀ p : ℝ,
        let w := (3 * p / (8 * ρ * R ^ 3)) • v
        w ∈ (⨅ n, K n) ∧ I w = p ∧
          3 * p ^ 2 / (16 * ρ * R ^ 3) = ρ / 2 * ‖w‖ ^ 2 := by
  obtain ⟨v, hv, hmass⟩ := exists_limit hρ hinner hlim
  have hmem := limit_mem_iInf hK hclosed hb hv
  have hrepr : ∀ u ∈ (⨅ n, K n), I u = ρ * ⟪v, u⟫_ℝ :=
    fun u hu => impulse_of_tendsto hv (hI u hu)
  refine ⟨v, hv, hmem, hmass, ?_, disk_sharpness hρ hR hmass hmem hrepr⟩
  intro u hu
  have hp := hrepr u hu
  exact ⟨hp, disk_bound hρ hR hmass hp, disk_eq_iff hρ hR hmass hp⟩

end Vortex.Disk
end
