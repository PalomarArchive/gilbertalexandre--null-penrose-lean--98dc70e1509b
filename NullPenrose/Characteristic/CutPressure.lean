module

public import NullPenrose.Characteristic.CutAcceleration

/-!
# Transport of the transverse expansion

The coordinate Hessian in the transformed Christoffel symbol cancels
against the acceleration of the terminal embedding. The result is the
trace of the conjugate second form of the given cut.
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

open Collar (graphPoint cutDir cutCurve cutVelocity)

local notation "C" => S.normalized
local notation "P" => S.input.map

variable (h : S.normalized.S.NullConvergence)

local notation "D" => S.normalized.data h


variable {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1)
include hx ha hu

lemma form_eq :
    S.form x a = S.hess x a - (C).M.K (S.target x)
      (S.dir x a) (S.dir x a) ((D).graphNormal x) := by
  have ht : Tan (S.target x).2.2 (S.dir x a) := ha
  have hn := S.graph_normal_tan h hx
  have he := (S.target_at hx).koszul G.M ht ht hn
  rw [S.target_eq,S.push_dir ha,S.push_normal h hx] at he
  change _ = _ - ((P).pullback G.M).K _ _ _ _
  rw [he,form,S.accel_eq hx ha hu,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    G.M.symm _ (S.outgoing x),S.normal_pair hx]
  ring

lemma liftJet_eq :
    proj x ((D).liftJet (S.base x) (S.dir x a) (S.dir x a)) =
      horizontal ((tgrad S.R x ⬝ᵥ a) • a) := by
  have he := (D).graph_change hx ha hu ha
  simp only [Data.liftJet,dir,cutDir,zero_smul,add_zero,mul_zero,zero_mul]
  exact Prod.ext rfl (Prod.ext rfl he)

lemma acceleration_eq :
    (D).acceleration x a = S.hess x a • ell +
      (D).connection (S.base x) (S.dir x a) (S.dir x a) := by
  have ht : (D).liftedCurve x a 0 = (D).lift (S.target x) (S.dir x a) := by
    rw [Data.liftedCurve,Collar.cutVelocity_zero,cutCurve,gc_zero]
    rfl
  rw [Data.acceleration,(D).derivative_projection hx ha hu,ht,Data.connection]
  change _ + (D).spin (S.base x) (S.dir x a) _ =
    _ + (proj x _ + (D).spin (S.base x) (S.dir x a) _)
  rw [S.liftJet_eq h hx ha hu,← add_assoc]
  congr 1
  simp only [ell,horizontal,Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add,
    add_zero,smul_eq_mul,mul_one,mul_zero]
  rfl

lemma form_geometric : S.form x a = (D).graphForm x a := by
  have ht : Tan (S.base x).2 (S.dir x a) := ha
  have hn := S.graph_normal_tan h hx
  rw [S.form_eq h hx ha hu,Data.graphForm,S.acceleration_eq h hx ha hu,
    target,(C).koszul h (S.base_mem hx) ht ht hn,flat_add,flat_smul]
  have he : (D).lift (atH (S.base x)) ((D).graphNormal x) = (D).N x :=
    (D).normal_lift hx
  rw [he,show flat ell ((D).N x) = -1 by simp [Collar.Fields.flat,ell,Data.N]]
  ring

omit hx ha hu in
theorem pressure_geometric (θ φ : ℝ) :
    S.pressure θ φ = (D).graphExpansion θ φ := by
  have F := frameS θ φ
  dsimp only [pressure,Data.graphExpansion]
  rw [S.form_geometric h F.hxx F.hux F.hu,S.form_geometric h F.hxx F.hvx F.hv]
  rfl

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
