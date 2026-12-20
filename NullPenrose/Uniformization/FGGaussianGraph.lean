module

public import NullPenrose.Characteristic.CutFlux
public import NullPenrose.Uniformization.FGGaussianIdentification

/-!
# Terminal graph of a Gaussian source

The screen pressure is obtained by solving the cross-focusing equation.
Its terminal value and connection agree with the normal first variations
of the actual graph in the original coordinate metric.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace Trace

variable {G : Affine.Geometry} (Y : Affine.Sky G) {ν : ℝ}
  (H : Y.normalized.Admissible ν)

local notation "C" => Y.normalized
local notation "D" => Y.normalized.data H.dominant.convergence

def p₀ := fun x => pressure H (0,x)

lemma p₀_cont : Continuous (p₀ Y H) :=
  (pressure_cont H).comp (continuous_const.prodMk continuous_id)

lemma torsion_C1 : ContDiff ℝ 1 (C).M.torsion := (C).torsion_C2.of_le (by norm_num)

include H

lemma pressure_eq (θ φ : ℝ) :
    (C).S.rawPg (C).M.torsion (pressure H) θ φ = Y.pressure θ φ := by
  rw [Y.pressure_geometric H.dominant.convergence,(D).graphExpansion_eq]
  rfl

lemma prescribed_eq (θ φ : ℝ) :
    (C).S.rawPg (C).M.torsion
      ((C).S.prescribed (C).M.torsion (stress H) (p₀ Y H) ν) θ φ =
        Y.pressure θ φ := by
  let x := nVec θ φ
  have hx : x ∈ S2 := nVec_dot_self _ _
  have hz : ((C).S.T x,x) ∈ tube (C).S.T := ⟨hx,((C).S.hT _ hx).le,le_rfl⟩
  have he := (C).S.prescribed_unique (C).M.torsion (stress H) (torsion_C1 Y)
    (stress_cont H) ν (pressure_cont H) (cross H) hz
  rw [← pressure_eq Y H]
  dsimp only [ScreenMetric.rawPg]
  exact congrArg (· + _) he

lemma Z_eq {x : V3} (hx : x ∈ S2) :
    (C).S.rawZ (C).M.torsion x = Y.Z x := by
  obtain ⟨θ,φ,rfl⟩ := exists_nVec_eq hx
  rw [Y.Z_eq H.dominant.convergence θ φ,← H.optical.Z_eq]
  exact ((C).S.graph_connection (C).M.torsion (stress H) (pressure H) (torsion_C1 Y)
    (stress_cont H) (pressure_cont H) (dominant H) (pressure_initial H) (θ,φ)).symm

lemma connection_pair {x a : V3} (hx : x ∈ S2) (ha : x ⬝ᵥ a = 0) :
    LastCut.affineConnection (C).S (C).M.torsion x ⬝ᵥ a =
      Y.connection x ⬝ᵥ a := by
  have h := congrArg (fun Z => Z ⬝ᵥ a) (Z_eq Y H hx)
  rw [LastCut.rawZ_pair _ _ _ _ ha,Y.Z_dot ((dotProduct_comm _ _).trans ha)] at h
  exact add_right_cancel h

end Trace
end GaussianEnd

end NullPenrose.Uniformization.FG
end
