-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.ThinDisk
public import Vortex.Solenoidal
public import Vortex.Neumann

@[expose] public section
noncomputable section

open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.Disk
open CurlTests Solenoidal

def traceBelow (R r : ℝ) := 2 / π * Real.sqrt (R^2 - r^2)
def traceAbove (R r : ℝ) := -traceBelow R r

/-- Face limits from the two sides of the disk, including the rim. -/
def Traces (R : ℝ) (φ : X → ℝ) (lo hi : ℝ → ℝ) : Prop :=
  ∀ x ∈ disk R,
    Tendsto (fun t : ℝ => φ (x - t • unitVec 2)) (𝓝[>] 0) (𝓝 (lo ‖x‖)) ∧
    Tendsto (fun t : ℝ => φ (x + t • unitVec 2)) (𝓝[>] 0) (𝓝 (hi ‖x‖))

def HasJump (R U : ℝ) (w : Flow) : Prop :=
  ∃ (φ : X → ℝ) (lo hi : ℝ → ℝ), ContDiffOn ℝ ∞ φ (disk R)ᶜ ∧
    agrees (disk R)ᶜ w (grad φ) ∧ Traces R φ lo hi ∧
    ∀ r ∈ Set.Icc (0:ℝ) R, lo r - hi r = 4/π * U * Real.sqrt (R^2-r^2)

/-- The vertical component has limit one at every interior face point. -/
def UnitNormal (R : ℝ) (w : Flow) : Prop :=
  ∃ f : X → X, ⇑w =ᵐ[volume] f ∧ ∀ x ∈ disk R, ‖x‖ < R →
    Tendsto (fun y => f y 2) (𝓝 x) (𝓝 1)

/-- The two-face Green formula for radial traces and unit normal tests.
The bottom face contributes with a positive sign. -/
def FaceGreen (R : ℝ) : Prop :=
  ∀ (φ : X → ℝ) (w : Flow) (lo hi : ℝ → ℝ),
    ContDiffOn ℝ ∞ φ (disk R)ᶜ → agrees (disk R)ᶜ w (grad φ) →
    MemLp (fun x => φ x / (1 + ‖x‖)) 2 volume →
    Continuous lo → Continuous hi → Traces R φ lo hi →
    ∀ F ∈ sol, UnitNormal R F →
      ⟪F,w⟫_ℝ = ∫ r in (0:ℝ)..R, 2 * π * r * (lo r - hi r)

variable {R ρ : ℝ}

theorem face_integral (hR : 0 < R) :
    (∫ r in (0:ℝ)..R, 2 * π * r * (traceBelow R r - traceAbove R r)) = 8/3 * R^3 := by
  let p : ℝ := 3/2
  let f := fun r : ℝ => (-8/3 : ℝ) * (R^2 - r^2)^p
  let g := fun r : ℝ => 2 * π * r * (traceBelow R r - traceAbove R r)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have hx : HasDerivAt (fun r : ℝ => R^2 - r^2) (-(2*x)) x := by
      simpa using ((hasDerivAt_id' x).pow 2).const_sub (R^2)
    have hp := Real.hasDerivAt_rpow_const (x := R^2-x^2) (p := p)
      (Or.inr (by norm_num [p]))
    have h : HasDerivAt f ((-8/3 : ℝ) * ((p * (R^2-x^2)^(p-1)) * (-(2*x)))) x :=
      (hp.comp x hx).const_mul _
    convert h using 1
    simp only [g, traceAbove, traceBelow, Real.sqrt_eq_rpow, show p-1 = 1/2 by norm_num [p]]
    unfold p
    field_simp
    ring
  have hg : Continuous g := by unfold g traceAbove traceBelow; fun_prop
  change (∫ r in (0:ℝ)..R, g r) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hg.intervalIntegrable _ _)]
  have he : (R^2)^p = R^3 := by
    rw [← Real.rpow_natCast_mul hR.le, show (↑(2:ℕ) : ℝ)*p = ↑(3:ℕ) by norm_num [p],
      Real.rpow_natCast]
  simp only [f, sub_self, Real.zero_rpow (show p ≠ 0 by norm_num [p]),
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, he]
  ring

theorem test_normal (hr : 0 < R) (η : Cutoff (oblate R hr 0)) :
    UnitNormal R (η.tests 0 (.inl 2)) := by
  refine ⟨_,η.test_rep _ _,fun x _ hx => ?_⟩
  have hx' : x ∈ (oblate R hr 0).set := by
    change ell 0 x < R^2
    simp [ell, sq_lt_sq₀ (norm_nonneg _) hr.le, hx]
  apply tendsto_const_nhds.congr'
  filter_upwards [((oblate R hr 0).isOpen.mem_nhds hx')] with y hy
  have ht : curl (vectorPotential η.value 0 (.inl 2)) y = unitVec 2 :=
    cut_linear η.value 0 (unitVec 2) y (η.near y (subset_closure hy))
  simp [ht, unit_coord]

theorem scale_jump {φ : X → ℝ} {w : Flow} (hs : ContDiffOn ℝ ∞ φ (disk R)ᶜ)
    (ha : agrees (disk R)ᶜ w (grad φ)) (ht : Traces R φ (traceBelow R) (traceAbove R))
    (U : ℝ) : HasJump R U (U • w) := by
  refine ⟨fun x => U * φ x, fun r => U * traceBelow R r, fun r => U * traceAbove R r,
    contDiffOn_const.mul hs, ?_, ?_, ?_⟩
  · filter_upwards [ha, Lp.coeFn_smul U w] with x hx he h
    rw [he, Pi.smul_apply, hx h]
    ext i
    change U * fderiv ℝ φ x (unitVec i) = fderiv ℝ (U • φ) x (unitVec i)
    rw [fderiv_const_smul_field]
    rfl
  · exact fun x hx => ⟨((ht x hx).1.const_mul U), ((ht x hx).2.const_mul U)⟩
  · intro r _
    unfold traceAbove traceBelow
    ring

/-- For a classical unit translating potential with the two face traces,
the Green identity identifies the unique optimizer at every axial impulse. -/
theorem translating_sheet (hr : 0 < R) (hρ : 0 < ρ)
    (hex : ∀ n, (oblate R hr n).ExteriorExact)
    (hd : ∀ n, (oblate R hr n).ExteriorDensity)
    (η : Cutoff (oblate R hr 0))
    (hLamb : Tendsto (fun n => ρ * ‖(oblate R hr n).lift (η.tests 0 (.inl 2))‖^2)
      atTop (𝓝 (8/3 * ρ * R^3)))
    (hg : FaceGreen R) {w : Flow} {φ : X → ℝ}
    (hw : w ∈ admissible (disk R)) (hn : UnitNormal R w)
    (hs : ContDiffOn ℝ ∞ φ (disk R)ᶜ) (ha : agrees (disk R)ᶜ w (grad φ))
    (hm : MemLp (fun x => φ x / (1 + ‖x‖)) 2 volume)
    (ht : Traces R φ (traceBelow R) (traceAbove R)) (p : ℝ) :
    let I := fun u => η.impulse 0 ρ u (.inl 2)
    let U := 3*p/(8*ρ*R^3)
    U • w ∈ admissible (disk R) ∧ I (U • w) = p ∧
      HasJump R U (U • w) ∧ kinetic ρ (U • w) = 3*p^2/(16*ρ*R^3) ∧
      ∀ u ∈ admissible (disk R), I u = p →
        3*p^2/(16*ρ*R^3) ≤ kinetic ρ u ∧
        (kinetic ρ u = 3*p^2/(16*ρ*R^3) ↔ u = U • w) := by
  have hlo : Continuous (traceBelow R) := by unfold traceBelow; fun_prop
  have hpair (F : Flow) (hF : F ∈ sol) (hf : UnitNormal R F) :
      ⟪F,w⟫_ℝ = 8/3 * R^3 :=
    (hg φ w _ _ hs ha hm hlo hlo.neg ht F hF hf).trans (face_integral hr)
  have hww : ‖w‖^2 = 8/3 * R^3 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hpair _ hw.1 hn
  have hI : η.impulse 0 ρ w (.inl 2) = ρ * (8/3 * R^3) := by
    rw [η.impulse_eq, moments, hpair _ (η.test_sol div_curl 0 (.inl 2)) (test_normal hr η)]
  obtain ⟨v,_,_,he,hp⟩ := axial_sheet hr hρ div_curl
    (fun n => Region.no_periods (hex n) (hd n)) η hLamb
  have hmin := (he w hw).2
  dsimp only at hmin
  rw [hI] at hmin
  have hcoef : 3 * (ρ * (8/3 * R^3)) / (8*ρ*R^3) = 1 := by field_simp
  rw [hcoef,one_smul] at hmin
  have heq : w = v := hmin.mp (by rw [kinetic,hww]; field_simp; ring)
  subst v
  obtain ⟨hsup,himp,hcost⟩ := hp p
  refine ⟨hsup,himp,scale_jump hs ha ht _,hcost.symm,fun u hu hi => ?_⟩
  have h := he u hu
  dsimp only at hi h
  rw [hi] at h
  exact ⟨h.1,eq_comm.trans h.2⟩

end Vortex.Disk
end
