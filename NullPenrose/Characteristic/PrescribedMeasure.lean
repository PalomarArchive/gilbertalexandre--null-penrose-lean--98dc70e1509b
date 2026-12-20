module

public import NullPenrose.Characteristic.PrescribedPressure

/-!
# Cut observables of a normalized spacetime

Graph pressure, Gauss curvature and the scaled connection give the
same mass aspect whether read directly in spacetime or extracted from
the optical collar.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (graphPoint cutDir cutVelocity)
namespace Chart

variable (C : Chart) (hg : ContDiff ℝ 6 C.M.g) (ht : ContDiff ℝ 6 C.S.T)
  (h : InitiallyTrapped C.M)

local notation "A" => C.sky hg ht h

variable (hc : C.S.NullConvergence)
local notation "D" => C.data hc

lemma sky_curvature (θ φ : ℝ) : (A).curvature θ φ = (D).graphGauss θ φ := by
  have hr : ContDiff ℝ 2 (fun x => Real.log ((A).R x)) :=
    ((A).R_C5.of_le (by norm_num)).log (fun x => ((A).R_pos x).ne')
  have hd := (D).radius_C2.log (fun x => ((D).radius_pos x).ne')
  have he (a b : ℝ) : Real.log ((A).R (nVec a b)) = Real.log ((D).radius (nVec a b)) :=
    congrArg Real.log ((C.sky_radius hg ht h (nVec_dot_self a b)).trans
      ((D).radius_eq (nVec_dot_self a b)).symm)
  rw [Sky.curvature_eq,(D).graphGauss_eq,lapS_sphere hr hd he,(D).radius_eq (nVec_dot_self _ _),
    C.sky_radius hg ht h (nVec_dot_self _ _)]
  rfl

theorem sky_measured (ν : ℝ) : (A).measured ν = (D).measured ν := by
  funext θ φ
  have hZ (a b : ℝ) := C.sky_Z hg ht h hc (nVec_dot_self a b)
  dsimp only [Sky.measured,Data.measured]
  rw [C.sky_curvature hg ht h hc,Sky.transverse_expansion,C.sky_pressure hg ht h hc,
    divS_congr_S2 (A).Z_C1 (D).Z_C1 hZ,hZ,C.sky_radius hg ht h (nVec_dot_self _ _)]
  rfl

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
