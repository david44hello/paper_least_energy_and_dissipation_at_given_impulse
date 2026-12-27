-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.SmoothAxis
public import Vortex.Joint
public import Vortex.Localization

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Vortex

open scoped ContDiff
namespace SmoothAxis

variable {a o : X} {R : ℝ → X → X} {D : Region}

def TestInvariant (D : Region) (R : ℝ → X → X) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t : ℝ,
    (∫ x in D.set, φ (R t x)) = ∫ x in D.set, φ x

/-- A non-invariant point would be detected by a nonnegative smooth bump. -/
theorem test_forces_image (hR : Rotation a o R) (hinv : TestInvariant D R)
    (t : ℝ) : R t '' D.set ⊆ closure D.set := by
  rintro _ ⟨x,hx,rfl⟩
  by_contra h
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds (show R t x ∈ (closure D.set)ᶜ from h))
  let b : ContDiffBump (R t x) := ⟨r/2,r,by positivity,by linarith⟩
  have hz : (∫ y in D.set, b y) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
    apply image_eq_zero_of_notMem_tsupport
    rw [b.tsupport_eq]
    exact fun hp => hs hp (subset_closure hy)
  rw [← hinv b b.contDiff b.hasCompactSupport t] at hz
  obtain ⟨hf,hc⟩ := hR.pullback b b.contDiff b.hasCompactSupport t
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun y => b.nonneg' (R t y))
    (hf.continuous.integrable_of_hasCompactSupport hc).restrict).mp hz
  have hpt := Measure.eqOn_open_of_ae_eq hzero D.isOpen
    hf.continuous.continuousOn continuous_const.continuousOn hx
  have hh : b (R t x) = 0 := hpt
  exact one_ne_zero (b.eventuallyEq_one.eq_of_nhds.symm.trans hh)

theorem test_iff (hR : Rotation a o R) (hr : interior (closure D.set) = D.set)
    (ho : ∀ t, IsOpenMap (R t)) (hi : ∀ t x, R (-t) (R t x) = x) :
    TestInvariant D R ↔ ∀ t x, x ∈ D.set → R t x ∈ D.set := by
  constructor
  · intro h t x hx
    have him := ((ho t D.set D.isOpen).subset_interior_iff).mpr (test_forces_image hR h t)
    rw [hr] at him
    exact him ⟨x,hx,rfl⟩
  · intro h φ hf _ t
    have he (x : X) : R t x ∈ D.set ↔ x ∈ D.set :=
      ⟨fun hx => hi t x ▸ h (-t) _ hx,h t x⟩
    rw [← integral_indicator D.isOpen.measurableSet, ← integral_indicator D.isOpen.measurableSet]
    have hh : D.set.indicator (fun x => φ (R t x)) = D.set.indicator φ ∘ R t := by
      classical
      ext x
      simp only [Set.indicator_apply, Function.comp_apply, he]
    rw [hh, Function.comp_def, ← integral_map (hR.preserves_volume t).measurable.aemeasurable
      (hf.continuous.measurable.indicator D.isOpen.measurableSet).aestronglyMeasurable,
      (hR.preserves_volume t).map_eq]

theorem components {κ : Type*} (E : κ → Region)
    (hu : D.set = ⋃ i, (E i).set) (hd : Pairwise fun i j => Disjoint (E i).set (E j).set)
    (hR : Rotation a o R) (hc : ∀ x, Continuous fun t => R t x) :
    (∀ t x, x ∈ D.set → R t x ∈ D.set) ↔
      ∀ i t x, x ∈ (E i).set → R t x ∈ (E i).set := by
  rw [hu]
  constructor
  · intro h i t x hx
    let S := {t | R t x ∈ (E i).set}
    have ho : IsOpen S := (E i).isOpen.preimage (hc x)
    have he : Sᶜ = ⋃ j, ⋃ (_ : j ≠ i), {s | R s x ∈ (E j).set} := by
      ext s
      constructor
      · intro hs
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (h s x (Set.mem_iUnion.mpr ⟨i,hx⟩))
        exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨fun hji => hs (show R s x ∈ (E i).set by rw [← hji]; exact hj),hj⟩⟩
      · intro hs hi
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hs
        obtain ⟨hne,hm⟩ := Set.mem_iUnion.mp hj
        exact Set.disjoint_left.mp (hd hne) hm hi
    have hcl : IsClosed S := by
      rw [← isOpen_compl_iff,he]
      exact isOpen_iUnion fun j => isOpen_iUnion fun _ => (E j).isOpen.preimage (hc x)
    have hh : IsClopen S := ⟨hcl,ho⟩
    have hu' := hh.eq_univ ⟨0,by simpa [S,hR.at_zero] using hx⟩
    change t ∈ S
    rw [hu']
    trivial
  · intro h t x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i,h i t x hi⟩

end SmoothAxis

end Vortex
end
