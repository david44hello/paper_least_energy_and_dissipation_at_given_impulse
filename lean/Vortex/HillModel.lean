-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.SwirlingHill
public import Vortex.BallMass
public import Vortex.SheetAttainment
public import Vortex.GlobalShift

@[expose] public section
noncomputable section

open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ContDiff

namespace Vortex.ClassicalHill

open SwirlProfile

def core (R ρ : ℝ) (I y : X) : X :=
  (1 / (2*π*ρ*R^3)) • I + (5 / (4*π*ρ*R^5)) • Swirl.q R I y

def far (R ρ : ℝ) (I y : X) : X :=
  (1 / (2*π*ρ*R^3)) • grad (SphereTest.phi R I) y

def profile (R ρ : ℝ) (o I x : X) : X :=
  if ‖x-o‖ < R then core R ρ I (x-o) else far R ρ I (x-o)

variable {D : Region} {R : ℝ}

def velocity (η : Cutoff D) (hr : 0 < R) (ρ : ℝ) (o I : X) : Flow :=
  (1/(2*π*ρ*R^3)) • Truncated.field hr o I +
    (2*R^2/35) • vorticity η R ρ o I.ofLp

def vort (η : Cutoff D) (ρ : ℝ) (o I : X) : Flow :=
  (2/ρ) • D.optimum (η.rotations o) I.ofLp

end Vortex.ClassicalHill
end
