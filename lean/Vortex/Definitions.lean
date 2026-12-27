-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology

section
namespace Vortex
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def synth (v : ι → H) (q : ι → ℝ) := ∑ i, q i • v i
def moments (c : ℝ) (v : ι → H) (u : H) : ι → ℝ := fun i => c * ⟪v i, u⟫_ℝ
def tensor (c : ℝ) (v : ι → H) : Matrix ι ι ℝ := c • gram ℝ v
def form (M : Matrix ι ι ℝ) (p : ι → ℝ) : ℝ := p ⬝ᵥ (M⁻¹ *ᵥ p)
def leastField (c : ℝ) (v : ι → H) (p : ι → ℝ) : H :=
  synth v ((tensor c v)⁻¹ *ᵥ p)
end Vortex
end

section
namespace Vortex
variable {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def project (S : Submodule ℝ H) [S.HasOrthogonalProjection] (v : ι → H) : ι → H :=
  fun i => S.starProjection (v i)
def dropped (S : Submodule ℝ H) [S.HasOrthogonalProjection] (v : ι → H) : ι → H :=
  fun i => v i - project S v i
end Vortex
end

section
namespace Vortex
abbrev Axis := Fin 3
abbrev Six := Axis ⊕ Axis
abbrev X := EuclideanSpace ℝ Axis
abbrev Flow := Lp X 2 (volume : Measure X)
def unitVec (i : Axis) : X := EuclideanSpace.single i 1
def cross (a b : X) : X := WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)
def curl (f : X → X) (x : X) : X :=
  ∑ i : Axis, cross (unitVec i) (fderiv ℝ f x (unitVec i))
def grad (f : X → ℝ) (x : X) : X :=
  WithLp.toLp 2 (fun i => fderiv ℝ f x (unitVec i))
def agrees (Ω : Set X) (u : Flow) (f : X → X) : Prop :=
  ∀ᵐ x ∂volume, x ∈ Ω → u x = f x
def vanish (Ω : Set X) : Submodule ℝ Flow where
  carrier := {u | agrees Ω u 0}
  zero_mem' := by
    change agrees Ω 0 0
    filter_upwards [Lp.coeFn_zero X 2 (volume : Measure X)] with x hx _
    exact hx
  add_mem' := by
    intro u v hu hv
    change agrees Ω u 0 at hu
    change agrees Ω v 0 at hv
    change agrees Ω (u+v) 0
    filter_upwards [hu, hv, Lp.coeFn_add u v] with x h k hx he
    rw [hx]
    simp [h he, k he]
  smul_mem' := by
    intro c u hu
    change agrees Ω u 0 at hu
    change agrees Ω (c • u) 0
    filter_upwards [hu, Lp.coeFn_smul c u] with x h hx he
    simp [hx, h he]
def disjoint_inner {Ω : Set X} {u v : Flow}
    (hu : u ∈ vanish Ω) (hv : v ∈ vanish Ωᶜ) : ⟪u,v⟫_ℝ = 0 := by
  change agrees Ω u 0 at hu
  change agrees Ωᶜ v 0 at hv
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu, hv] with x h k
  by_cases hx : x ∈ Ω
  · simp [h hx]
  · simp [k hx]
def vanish_dual {Ω : Set X} (hΩ : MeasurableSet Ω) : (vanish Ωᶜ)ᗮ = vanish Ω := by
  refine le_antisymm ?_ (fun u hu => (Submodule.mem_orthogonal' _ _).2
    (fun _ hv => disjoint_inner hu hv))
  intro u hu
  let w := ((Lp.memLp u).indicator hΩ.nullMeasurableSet).toLp _
  have hw : ⇑w =ᵐ[volume] Ω.indicator u := MemLp.coeFn_toLp _
  have hwm : w ∈ vanish Ωᶜ := by
    change agrees Ωᶜ w 0
    filter_upwards [hw] with x he hx
    exact he.trans (Set.indicator_of_notMem hx _)
  have hsub : u - w ∈ vanish Ω := by
    change agrees Ω (u-w) 0
    filter_upwards [hw, Lp.coeFn_sub u w] with x he hs hx
    rw [hs]
    simp [he, hx]
  have he := disjoint_inner hsub hwm
  rw [inner_sub_left, Submodule.inner_left_of_mem_orthogonal hwm hu, zero_sub,
    neg_eq_zero, inner_self_eq_zero] at he
  rwa [he, sub_zero] at hsub
open scoped ContDiff in
def gradients : Submodule ℝ Flow :=
  Submodule.span ℝ {g : Flow | ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (g : X → X) =ᵐ[volume] grad f}
abbrev sol : Submodule ℝ Flow := gradientsᗮ
def confined (Ω : Set X) : Submodule ℝ Flow := sol ⊓ vanish Ωᶜ
def confined_closed {Ω : Set X} (hΩ : MeasurableSet Ω) :
    IsClosed (confined Ω : Set Flow) := by
  change IsClosed ((sol : Set Flow) ∩ (vanish Ωᶜ : Set Flow))
  rw [← vanish_dual hΩ.compl]
  exact (Submodule.isClosed_orthogonal _).inter (Submodule.isClosed_orthogonal _)
open scoped ContDiff in
def exteriorTests (Ω : Set X) : Submodule ℝ Flow :=
  Submodule.span ℝ {g : Flow | ∃ f : X → X, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ (closure Ω)ᶜ ∧ (g : X → X) =ᵐ[volume] curl f}
def admissible (Ω : Set X) : Submodule ℝ Flow := sol ⊓ (exteriorTests Ω)ᗮ
def kinetic (ρ : ℝ) (u : Flow) := ρ / 2 * ‖u‖^2
def enstrophy (ω : Flow) := ‖ω‖^2
def dissipation (μ : ℝ) (ω : Flow) := μ * enstrophy ω
def helicity (u ω : Flow) := ⟪u,ω⟫_ℝ
end Vortex
end

section
namespace Vortex
structure Region where
  set : Set X
  isOpen : IsOpen set
  nonempty : set.Nonempty
  bounded : Bornology.IsBounded set
namespace Region
variable (D : Region)
def outer : Submodule ℝ Flow := sol ⊓ vanish D.set
instance outerComplete : CompleteSpace D.outer := by
  have h := confined_closed D.isOpen.measurableSet.compl
  simp only [confined, compl_compl] at h
  exact h.completeSpace_coe
abbrev inside := confined D.set
instance insideComplete : CompleteSpace D.inside :=
  (confined_closed D.isOpen.measurableSet).completeSpace_coe
def potential : Submodule ℝ Flow := sol ⊓ D.outerᗮ
def lift (v : Flow) := v - D.outer.starProjection v
variable {ι : Type*}
def kirchhoff (v : ι → Flow) := fun i => D.lift (v i)
end Region
end Vortex
end

section
open scoped ContDiff
namespace Vortex.Rigid
variable {Ω : Set X}
def rigid (o : X) : Six → X → X :=
  Sum.elim (fun i _ => unitVec i) (fun i x => cross (unitVec i) (x - o))
end Vortex.Rigid
end

section
open scoped ContDiff
namespace Vortex.Covariance
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def crossMatrix (a : Axis → ℝ) : Matrix Axis Axis ℝ :=
  LinearMap.toMatrix' (crossProduct a)
def shear (a : Axis → ℝ) (k : ℝ) : Matrix Six Six ℝ :=
  Matrix.fromBlocks 1 0 ((-k) • crossMatrix a) 1
end Vortex.Covariance
end

section
open scoped ContDiff
namespace Vortex.CurlTests
def crossB : X →L[ℝ] X →L[ℝ] X :=
  let e : X ≃ₗ[ℝ] (Axis → ℝ) := WithLp.linearEquiv 2 ℝ (Axis → ℝ)
  let B := (crossProduct (R := ℝ)).compl₁₂ e.toLinearMap e.toLinearMap
  (B.compr₂ e.symm.toLinearMap).toContinuousBilinearMap
def crossB_apply (a b : X) : crossB a b = cross a b := rfl
end Vortex.CurlTests
end

section
namespace Vortex
open CurlTests Rigid
open scoped ContDiff
def vectorPotential (η : X → ℝ) (o : X) : Six → X → X :=
  Sum.elim (fun i y => (η y / 2) • cross (unitVec i) (y-o))
    (fun i y => (η y / 3) • cross (cross (unitVec i) (y-o)) (y-o))
def potential_smooth {η : X → ℝ} (hη : ContDiff ℝ ∞ η) (o : X) (i : Six) :
    ContDiff ℝ ∞ (vectorPotential η o i) := by
  rcases i with i | i <;>
    simp only [vectorPotential, Sum.elim_inl, Sum.elim_inr, ← crossB_apply] <;> fun_prop
def potential_compact {η : X → ℝ} (hη : HasCompactSupport η) (o : X) (i : Six) :
    HasCompactSupport (vectorPotential η o i) := by
  refine hη.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
  intro x hx he
  apply hx
  have hz : η x = 0 := he
  rcases i with i | i <;> simp [vectorPotential, hz]
def curl_mem {f : X → X} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    MemLp (curl f) 2 volume := by
  have hcont : Continuous (curl f) := by
    have hder := hf.continuous_fderiv (by simp)
    unfold curl
    simp only [← crossB_apply]
    fun_prop
  apply hcont.memLp_of_hasCompactSupport
  refine hfc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  by_contra h
  exact hx (by simp [curl, fderiv_of_notMem_tsupport ℝ h, cross])
structure Cutoff (D : Region) where
  value : X → ℝ
  smooth : ContDiff ℝ ∞ value
  compact : HasCompactSupport value
  near : ∀ x ∈ closure D.set, value =ᶠ[𝓝 x] fun _ => 1
namespace Region
end Region
namespace Cutoff
variable {D : Region} (η : Cutoff D)
def tests (o : X) (i : Six) : Flow :=
  (curl_mem (potential_smooth η.smooth o i) (potential_compact η.compact o i)).toLp _
def impulse (o : X) (ρ : ℝ) (u : Flow) : Six → ℝ :=
  fun i => ρ * ∫ x, ⟪u x, curl (vectorPotential η.value o i) x⟫_ℝ
end Cutoff
end Vortex
end

section
namespace Vortex
namespace Region
def harmonic (D : Region) := admissible D.set ⊓ D.outer
variable {D : Region} {κ : Type*} [Fintype κ] [DecidableEq κ]
def ExactPeriods (D : Region) (P : Flow →ₗ[ℝ] (κ → ℝ)) : Prop :=
  ∀ u : Flow, u ∈ D.potential ↔ u ∈ admissible D.set ∧ P u = 0
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def coupling (ρ : ℝ) (v : ι → Flow) (e : κ → Flow) : Matrix ι κ ℝ :=
  Matrix.of fun i j => moments ρ v (e j) i
end Region
end Vortex
end

section
namespace Vortex
open Rigid Covariance
namespace Region
variable (D : Region)
def NoPeriods : Prop := admissible D.set ≤ D.outerᗮ
end Region
end Vortex
end

section
namespace Vortex
namespace Region
def core (D : Region) (u : Flow) : Flow :=
  ((Lp.memLp u).indicator D.isOpen.measurableSet.nullMeasurableSet).toLp _
variable {D : Region}
end Region
namespace Cutoff
variable {D : Region} (η : Cutoff D)
def virtual (o : X) (ρ : ℝ) := tensor ρ (D.kirchhoff (η.tests o))
end Cutoff
end Vortex
end

section
namespace Vortex
open scoped ContDiff
namespace Region
def PotentialOn (D : Region) (u : Flow) (φ : X → ℝ) : Prop :=
  ContDiffOn ℝ ∞ φ (closure D.set)ᶜ ∧
  MemLp (fun x => φ x / (1 + ‖x‖)) 2 (volume.restrict (closure D.set)ᶜ) ∧
  agrees (closure D.set)ᶜ u (grad φ)
def ExteriorExact (D : Region) : Prop :=
  ∀ u ∈ admissible D.set, ∃ φ, D.PotentialOn u φ
def ExteriorDensity (D : Region) : Prop :=
  ∀ (u : Flow) (φ : X → ℝ), D.PotentialOn u φ →
    u ∈ (gradients ⊔ vanish D.setᶜ).topologicalClosure
variable {D : Region}
def Matched (D : Region) (f : X → X) (φ : X → ℝ) : Prop :=
  ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in D.setᶜ, ⟪grad φ x, grad ψ x⟫_ℝ) = -(∫ x in D.set, ⟪f x, grad ψ x⟫_ℝ)
end Region
end Vortex
end

section
namespace Vortex
def lineIntegral (γ : ℝ → X) (f : X → X) : ℝ :=
  ∫ t in (0:ℝ)..1, ⟪f (γ t), deriv γ t⟫_ℝ
def wire (α : ℝ → X) (x : X) : X :=
  (1/(4*π)) • ∫ t in (0:ℝ)..1,
    (‖x - α t‖^3 : ℝ)⁻¹ • cross (deriv α t) (x - α t)
end Vortex
end

section
namespace Vortex
open scoped ContDiff in
def HasVorticity (u w : Flow) : Prop :=
  u ∈ sol ∧ ∀ f : X → X, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ x, ⟪u x, curl f x⟫_ℝ) = ∫ x, ⟪w x, f x⟫_ℝ
namespace Region
variable {D : Region}
def Inversion (D : Region) : Prop :=
  ∀ w ∈ D.inside, ∃! u : Flow, HasVorticity u w
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def inertia (D : Region) (v : ι → Flow) := gram ℝ (project D.inside v)
def optimum (D : Region) (v : ι → Flow) (p : ι → ℝ) :=
  synth (project D.inside v) ((D.inertia v)⁻¹ *ᵥ p)
def linearImpulse (ρ : ℝ) (v : Axis → Flow) (w : Flow) : Axis → ℝ := (ρ/2) • moments 1 v w
end Region
end Vortex
end

section
namespace Vortex
namespace Cutoff
variable {D : Region} (η : Cutoff D)
def scale : Six → ℝ := Sum.elim (fun _ => 2) (fun _ => 3)
def modeTests (o : X) (i : Six) : Flow :=
  scale i • D.core ((show MemLp (vectorPotential η.value o i) 2 volume from
    (potential_smooth η.smooth o i).continuous.memLp_of_hasCompactSupport
      (potential_compact η.compact o i)).toLp _)
def rotations (o : X) : Axis → Flow := fun i => η.modeTests o (.inl i)
def inertia (o : X) := D.inertia (η.rotations o)
def coupled (o : X) := D.inertia (η.modeTests o)
end Cutoff
end Vortex
end

section
namespace Vortex
namespace Region
variable {κ : Type} {D : Region} {P : Flow →ₗ[ℝ] (κ → ℝ)}
def PotentialExact (D : Region) : Prop :=
  ∀ u ∈ D.potential, ∃ φ, D.PotentialOn u φ
def VanishingPeriods (D : Region) (P : Flow →ₗ[ℝ] (κ → ℝ)) : Prop :=
  ∀ u ∈ admissible D.set, P u = 0 ↔ ∃ φ, D.PotentialOn u φ
end Region
end Vortex
end

section
open scoped ContDiff
namespace Vortex.Region
variable {D : Region} {κ ι : Type}
def PeriodsOn (D : Region) (P : Flow →ₗ[ℝ] (κ → ℝ)) (γ : κ → ℝ → X) : Prop :=
  ∀ u ∈ admissible D.set, ∀ f : X → X, agrees (closure D.set)ᶜ u f →
    ContDiffOn ℝ 1 f (closure D.set)ᶜ → ∀ i, P u i = lineIntegral (γ i) f
def Weyl (D : Region) : Prop :=
  ∀ u ∈ admissible D.set, ∃ f : X → X, agrees (closure D.set)ᶜ u f ∧
    ContDiffOn ℝ 1 f (closure D.set)ᶜ
def GradientOn (D : Region) : Prop :=
  ∀ g ∈ solᗮ, ∀ f : X → X, agrees (closure D.set)ᶜ g f →
    ContDiffOn ℝ 1 f (closure D.set)ᶜ →
    ∃ φ : X → ℝ, ContDiffOn ℝ 1 φ (closure D.set)ᶜ ∧
      Set.EqOn (grad φ) f (closure D.set)ᶜ
structure ExteriorLoop (D : Region) (γ : ℝ → X) : Prop where
  smooth : ContDiff ℝ 1 γ
  exterior : ∀ t, γ t ∈ (closure D.set)ᶜ
  closed : γ 1 = γ 0
end Vortex.Region
end

section
namespace Vortex.Swirl
open scoped RealInnerProductSpace Gradient
abbrev E : Type := EuclideanSpace ℝ (Fin 3)
def V (u x : E) : E :=
  WithLp.toLp 2 (crossProduct u.ofLp x.ofLp)
def div (f : E → E) (x : E) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ f x (EuclideanSpace.single i 1) i
def t (R : ℝ) (b x : E) : E :=
  (R ^ 2 - ‖x‖ ^ 2) • V b x
end Vortex.Swirl
end

section
namespace Vortex
open Metric CurlTests
namespace Region
def BallGreen (o : X) (R : ℝ) : Prop :=
  ∀ f : X → X, ContDiff ℝ 1 f → (∀ x, Swirl.div f x = 0) →
    (∀ x : X, ‖x‖ = R → ⟪f x,x⟫_ℝ = 0) →
    ∀ w : Flow, ⇑w =ᵐ[volume] (ball o R).indicator (fun x => f (x-o)) → w ∈ sol
end Region
end Vortex
end

section
namespace Vortex
open Metric
def hillVorticity (R ρ : ℝ) (o : X) (I : Axis → ℝ) (x : X) : X :=
  (15/(4*π*ρ*R^5)) • cross (WithLp.toLp 2 I) (x-o)
end Vortex
end

section
open scoped ContDiff
namespace Vortex.HillTotals
open Metric
def swirlVelocity (R ρ : ℝ) (o L x : X) : X :=
  (105 / (16 * π * ρ * R ^ 7)) • Swirl.t R L (x - o)
end Vortex.HillTotals
end

section
namespace Vortex
open scoped ContDiff
namespace MeasureCurl
structure Polar where
  mass : Measure X
  localFinite : IsLocallyFiniteMeasure mass
  dir : X → X
  measurable : Measurable dir
  unit : ∀ᵐ x ∂mass, ‖dir x‖ = 1
def pairing (m : Polar) (f : X → X) := ∫ x, ⟪f x,m.dir x⟫_ℝ ∂m.mass
def IsCurl (m : Polar) (u : Flow) : Prop :=
  ∀ f : X → X, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ x, ⟪u x,curl f x⟫_ℝ) = pairing m f
def Approximable (f : X → X) (v : Flow) : Prop :=
  ∃ (g : ℕ → X → X) (w : ℕ → Flow) (s : Set X) (C : ℝ),
    IsCompact s ∧ (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n) ∧
      ⇑(w n) =ᵐ[volume] curl (g n) ∧ ∀ x, ‖g n x‖ ≤ s.indicator (fun _ => C) x) ∧
    (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧ Tendsto w atTop (𝓝 v)
structure SplitSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : X) (R : ℝ) (f : X → E) : Prop where
  continuous : Continuous f
  inner : ∃ g : X → E, ContDiff ℝ 1 g ∧ Set.EqOn f g (Metric.closedBall o R)
  outer : ∃ g : X → E, ContDiffOn ℝ 1 g {o}ᶜ ∧ Set.EqOn f g (Metric.ball o R)ᶜ
def CompactDensity : Prop :=
  ∀ (o : X) (R : ℝ), 0 < R → ∀ f : X → X,
    SplitSmooth o R f → HasCompactSupport f → ∀ v : Flow,
    ⇑v =ᵐ[volume] curl f → Approximable f v
def ScalarDensity : Prop :=
  ∀ (o : X) (R : ℝ), 0 < R → ∀ f : X → ℝ,
    SplitSmooth o R f → MemLp f 2 volume → ∀ v : Flow,
    ⇑v =ᵐ[volume] grad f → v ∈ gradients.topologicalClosure
end MeasureCurl
end Vortex
end

section
namespace Vortex
open HillTotals Metric MeasureCurl
namespace SwirlProfile
variable {D : Region} (η : Cutoff D) {R ρ μ : ℝ} {o : X}
def extension (R ρ : ℝ) (o L : X) : X → X :=
  (ball o R).indicator (swirlVelocity R ρ o L)
end SwirlProfile
end Vortex
end

section
namespace Vortex
namespace SwirlProfile
open HillTotals Metric MeasureCurl
structure HillData (R ρ : ℝ) (o I : X) (v w : Flow) : Prop where
  curl : HasVorticity v w
  profile : ⇑w =ᵐ[volume] (ball o R).indicator (hillVorticity R ρ o I.ofLp)
  even : ∃ H : X → X, agrees (ball o R) v (fun x => H (x-o)) ∧ ∀ y, H (-y) = H y
  energy : kinetic ρ v = 5 * ‖I‖^2 / (14*π*ρ*R^3)
  untwisted : helicity v w = 0
  regular : ∃ (K : NNReal) (h : X → X), LipschitzWith K h ∧ ⇑v =ᵐ[volume] h
end SwirlProfile
end Vortex
end

section
open scoped ContDiff
namespace Vortex.SmoothAxis
structure Rotation (a o : X) (R : ℝ → X → X) : Prop where
  at_zero : R 0 = id
  preserves_volume : ∀ t : ℝ, MeasurePreserving (R t) volume volume
  fixes_axis : ∀ t s : ℝ, R t (o + s • a) = o + s • a
  pullback : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t : ℝ, ContDiff ℝ ∞ (fun z => φ (R t z)) ∧ HasCompactSupport (fun z => φ (R t z))
  chain_rule : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ (t : ℝ) (x : X), HasDerivAt (fun s => φ (R s x))
      ⟪cross a (x - o), grad (fun z => φ (R t z)) x⟫_ℝ t
  continuous_deriv : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Continuous (fun p : ℝ × X =>
      ⟪cross a (p.2 - o), grad (fun z => φ (R p.1 z)) p.2⟫_ℝ)
end Vortex.SmoothAxis
end

section
open scoped RealInnerProductSpace Topology
namespace Vortex
def cpSq (p : ℝ) : ℝ :=
  2 * π^2 / (3 * sin (5*π/(2*p)) * (5:ℝ)^(5/(2*p)) * (2*p-5)^(1-5/(2*p)))
end Vortex
end

section
namespace Vortex
namespace Wake
def weight (p R : ℝ) (o x : X) : ℝ := 1 + (‖x-o‖ / R)^(2*p)
def momentDensity (p : ℝ) (o : X) (w : Flow) (x : X) := ‖x-o‖^(2*p) * ‖w x‖^2
def moment (p : ℝ) (o : X) (w : Flow) := ∫ x, momentDensity p o w x
def globalImpulse (ρ : ℝ) (o : X) (w : Flow) := (ρ/2) • ∫ x, cross (x-o) (w x)
def profileAt (p R c : ℝ) (o e x : X) := (c / weight p R o x) • cross e (x-o)
end Wake
end Vortex
end

section
namespace Vortex
namespace Wake
variable {p R ρ : ℝ} {o e : X} {w : Flow}
def sharp (p ρ Z M : ℝ) := cpSq p * ρ^2 * Z^((2*p-5)/(2*p)) * M^(5/(2*p))
end Wake
end Vortex
end

section
open scoped ContDiff
namespace Vortex.WakeDivergence
open CurlTests
def div (f : X → X) (x : X) : ℝ :=
  ∑ i : Axis, fderiv ℝ f x (unitVec i) i
end Vortex.WakeDivergence
end

section
namespace Vortex
namespace Wake
def Inversion : Prop :=
  ∀ w ∈ sol, Integrable (fun x => ‖w x‖) → Integrable (fun x => ‖x‖ * ‖w x‖) →
    ∃! u : Flow, HasVorticity u w
end Wake
end Vortex
end

section
open scoped ContDiff
namespace Vortex.SphereTest
open CurlTests
def weight (R : ℝ) (x : X) : ℝ :=
  if ‖x‖ ≤ R then 1 else R ^ 3 / ‖x‖ ^ 3
def phi (R : ℝ) (b x : X) : ℝ :=
  -(R ^ 3 / (2 * ‖x‖ ^ 3)) * ⟪b,x⟫_ℝ
def sheet (R : ℝ) (b x : X) : X :=
  if ‖x‖ < R then b else grad (phi R b) x
end Vortex.SphereTest
end

section
namespace Vortex
open MeasureCurl SphereTest Metric
namespace Truncated
variable {o : X} {R ρ : ℝ} {m : Polar} {u : Flow}
def finiteVariation (m : Polar) (o : X) : Prop :=
  Integrable (fun x => ((1 + ‖x-o‖)⁻¹)^2) m.mass
def eff (ρ R : ℝ) (o : X) (m : Polar) : X :=
  (ρ/2) • ∫ x, (weight R (x-o)) • cross (x-o) (m.dir x) ∂m.mass
end Truncated
end Vortex
end

section
open scoped ContDiff
namespace Vortex.Stroke
def Dp (p K ρ I M : ℝ) : ℝ :=
  if I ≠ 0 ∧ 0 < M then
    (|I| ^ 2 / (K * ρ ^ 2 * M ^ (5 / (2 * p)))) ^ (2 * p / (2 * p - 5))
  else 0
section
variable {p K ρ I M Z : ℝ}
end
abbrev timeMeasure (τ : ℝ) : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) τ)
end Vortex.Stroke
end

section
open scoped ContDiff
namespace Vortex.TimeBound
variable {D : Region}
def terminalFloor (η : Cutoff D) (o : X) (ρ : ℝ) (u : Flow) : ℝ :=
  let M := tensor ρ (fun i : Axis => D.kirchhoff (η.tests o) (.inl i))
  let I : Axis → ℝ := η.impulse o ρ u ∘ Sum.inl
  form M I / 2
end Vortex.TimeBound
end

section
open scoped ContDiff
namespace Vortex.Strain
open CurlTests
abbrev DerivTensor := Axis → Axis → Lp ℝ 2 (volume : Measure X)
def derivEntry (f : X → X) (i j : Axis) (x : X) : ℝ :=
  fderiv ℝ f x (unitVec i) j
def derivEntry_mem {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Axis) :
    MemLp (derivEntry f i j) 2 volume := by
  let P : X →L[ℝ] ℝ := EuclideanSpace.proj j
  have h : Continuous (fun x => fderiv ℝ f x (unitVec i)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (P.continuous.comp h).memLp_of_hasCompactSupport
    ((hc.fderiv_apply ℝ (unitVec i)).comp_left (map_zero P))
def gradientL2 {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : DerivTensor :=
  fun i j => (derivEntry_mem hf hc i j).toLp (derivEntry f i j)
def curlL2 {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Flow :=
  (curl_mem hf hc).toLp (curl f)
def Approximable (w : Flow) (G : DerivTensor) : Prop :=
  ∃ (f : ℕ → X → X) (hf : ∀ n, ContDiff ℝ ∞ (f n))
      (hc : ∀ n, HasCompactSupport (f n)),
    (∀ n x, Swirl.div (f n) x = 0) ∧
    (∀ i j, Tendsto (fun n => gradientL2 (hf n) (hc n) i j)
      atTop (𝓝 (G i j))) ∧
    Tendsto (fun n => curlL2 (hf n) (hc n)) atTop (𝓝 w)
def symPart (G : DerivTensor) : DerivTensor :=
  fun i j => (1 / 2 : ℝ) • (G i j + G j i)
def strainCost (μ : ℝ) (G : DerivTensor) : ℝ :=
  2 * μ * ∑ i, ∑ j, ‖symPart G i j‖ ^ 2
end Vortex.Strain
end

section
open MeasureTheory Filter
open scoped ContDiff
namespace Vortex.Strain
open CurlTests
def velocityL2 {f : X → X} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Flow :=
  (hf.continuous.memLp_of_hasCompactSupport hc).toLp f
def VelocityGradient (u : Flow) (G : DerivTensor) : Prop :=
  ∃ (f : ℕ → X → X) (hf : ∀ n, ContDiff ℝ ∞ (f n))
      (hc : ∀ n, HasCompactSupport (f n)),
    (∀ n x, Swirl.div (f n) x = 0) ∧
    (∀ i j, Tendsto (fun n => gradientL2 (hf n) (hc n) i j)
      atTop (𝓝 (G i j))) ∧
    Tendsto (fun n => velocityL2 (hf n) (hc n)) atTop (𝓝 u)
end Vortex.Strain
end

section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Vortex.RigidBody
open CurlTests
def rigidVelocity (V Ω o x : X) : X := V + cross Ω (x - o)
def fluidEnergy (ρ : ℝ) (B : Set X) (u : Flow) : ℝ :=
  ρ / 2 * ∫ x in Bᶜ, ‖u x‖ ^ 2
def fluidStrain (μ : ℝ) (B : Set X) (G : Strain.DerivTensor) : ℝ :=
  2 * μ * ∑ i, ∑ j, ∫ x in Bᶜ, (Strain.symPart G i j x) ^ 2
def RigidGradientOn (B : Set X) (G : Strain.DerivTensor) (V Ω o : X) : Prop :=
  ∀ᵐ x ∂volume, x ∈ B → ∀ i j : Axis,
    G i j x = Strain.derivEntry (rigidVelocity V Ω o) i j x
end Vortex.RigidBody
end

section
namespace Vortex.RigidBody
open Stroke MeasureCurl Truncated Wake TimeBound
def TimeMeasurable (w : ℝ → Flow) (τ : ℝ) : Prop :=
  letI : MeasurableSpace Flow := borel Flow
  AEMeasurable w (timeMeasure τ)
variable {τ ρ μ p R W : ℝ} {o : X} {u : Flow}
  {B : ℝ → Set X} {G : ℝ → Strain.DerivTensor} {w : ℝ → Flow}
def rate (μ : ℝ) (B : ℝ → Set X) (G : ℝ → Strain.DerivTensor) (t : ℝ) :=
  fluidStrain μ (B t) (G t)
def input (ρ μ τ : ℝ) (B : ℝ → Set X) (G : ℝ → Strain.DerivTensor) (u : Flow) :=
  fluidEnergy ρ (B τ) u + ∫ t in Set.Icc (0:ℝ) τ, rate μ B G t
structure Extension (τ : ℝ) (B : ℝ → Set X) (G : ℝ → Strain.DerivTensor)
    (w : ℝ → Flow) (u : Flow) : Prop where
  body : ∀ t, MeasurableSet (B t)
  rest : agrees (B τ) u 0
  gradient : ∀ᵐ t ∂timeMeasure τ, Strain.Approximable (w t) (G t) ∧
    ∃ V Ω x, RigidGradientOn (B t) (G t) V Ω x
end Vortex.RigidBody
end

end
