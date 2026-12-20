module

public import NullPenrose.Characteristic.CutTrace

/-!
# The terminal mass density in the original metric

We use the induced two-metric, the null expansion and the normal
connection of the actual terminal cut. No interior affine-coordinate
fields occur in the measurement.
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

namespace Affine

namespace Sky

variable {G : Geometry} (S : Sky G)

def surface : Collar.Fields where
  L z := Real.log (S.R z.2)
  W _ := 0
  p _ := 0
  hL := ((S.R_C5.of_le (by norm_num)).log (fun x => (S.R_pos x).ne')).comp contDiff_snd
  hW := contDiff_const
  hp := contDiff_const
  tangent := by simp

lemma T_C2 : ContDiff ℝ 2 S.T := S.T_C6.of_le (by norm_num)

lemma surface_radius (x : V3) : S.surface.cutRadius S.T x = S.R x :=
  Real.exp_log (S.R_pos x)

lemma surface_metric {x u v : V3} (hx : x ∈ S2) (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
    (S.surface.onCut S.T_C2).metric (atH (0,x)) (horizontal u) (horizontal v) =
      G.M.g (S.cut x) (S.V x u) (S.V x v) := by
  rw [S.surface.onCut_metric S.T_C2,S.surface.induced_metric,S.induced hx hu hv]
  change S.surface.cutRadius S.T x ^ 2 * _ = _
  rw [S.surface_radius]

def curvature (θ φ : ℝ) := S.surface.cutGauss S.T_C2 θ φ

lemma curvature_eq (θ φ : ℝ) : S.curvature θ φ =
    (1 - lapS (fun x => Real.log (S.R x)) θ φ) / S.R (nVec θ φ) ^ 2 := by
  rw [curvature,S.surface.cutGauss_eq S.T_C2,S.surface_radius]
  rfl

/-- Twice the mass aspect of the terminal cut. -/
def measured (ν θ φ : ℝ) :=
  let x := nVec θ φ
  let r := S.R x
  r^3 * S.curvature θ φ + r^2 * S.expansion S.normal θ φ +
    r * divS S.Z θ φ + r * (S.Z x ⬝ᵥ S.Z x) / 3 + ν * r^3

variable (h : S.normalized.S.NullConvergence)

local notation "D" => S.normalized.data h


lemma gauss_eq (θ φ : ℝ) : S.curvature θ φ = (D).graphGauss θ φ := by
  have hr : ContDiff ℝ 2 (fun x => Real.log (S.R x)) :=
    (S.R_C5.of_le (by norm_num)).log (fun x => (S.R_pos x).ne')
  have hd := (D).radius_C2.log (fun x => ((D).radius_pos x).ne')
  have he (a b : ℝ) : Real.log (S.R (nVec a b)) = Real.log ((D).radius (nVec a b)) :=
    congrArg Real.log ((D).radius_eq (nVec_dot_self a b)).symm
  rw [S.curvature_eq,(D).graphGauss_eq,lapS_sphere hr hd he,(D).radius_eq (nVec_dot_self _ _)]
  rfl

lemma optical_eq (ν : ℝ) : S.measured ν = (D).measured ν := by
  funext θ φ
  dsimp only [measured,Data.measured]
  rw [S.gauss_eq h,S.transverse_expansion,S.pressure_geometric h,S.divergence_eq h,S.Z_eq h]
  rfl

theorem measured_eq {ν : ℝ} (H : S.normalized.Admissible ν) :
    S.measured ν = S.normalized.measured ν :=
  (S.optical_eq H.dominant.convergence ν).trans H.aspect.symm

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
