module

public import NullPenrose.Characteristic.CutConnection

/-!
# Transport of the normal connection

Only the endpoint values of the scale and its angular derivative
survive. The derivative of the affine coordinate map in the mixed
angular and null directions supplies precisely the boost derivative.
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

lemma connection_symbol (x a : V3) :
    G.M.K (S.cut x) (S.V x a) (S.outgoing x) (S.normal x) = S.lower x a := by
  rw [outgoing,normal,Tetrad.k_smul']
  change S.lapse x * G.M.lowerForm _ _ _ (_ • _) = _
  rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ (S.lapse_pos x).ne']
  rfl

lemma mixed {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
    (S.target_at hx).chart.H 0 (S.dir x a) ell = fderiv ℝ S.lapse x a • ell := by
  have ht : Tan (S.target x).2.2 (S.dir x a) := ha
  rw [(S.target_at hx).hessian ht (ell_tan _), show inner (S.dir x a) ell = 0 by
    simp [inner,ell],zero_smul,sub_zero]
  have hp := ((P).D_C3.differentiable (by norm_num) (S.target x)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (S.target_deriv ha) (by rw [gc_zero])
  have hq := (S.lapse_C5.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x a) (gc_zero x a).symm
  have hd := (hp.clm_apply (hasDerivAt_const (0:ℝ) ell)).unique
    ((hq.smul_const ell).congr_of_eventuallyEq (Eventually.of_forall fun t =>
      S.push_ell (gc_unit hx hu ((dotProduct_comm _ _).trans ha) t)))
  simpa [Change.H] using hd

variable (h : S.normalized.S.NullConvergence)

local notation "D" => S.normalized.data h


lemma connection_eq {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
    S.connection x ⬝ᵥ a = (D).graphW x ⬝ᵥ a := by
  have ht : Tan (S.target x).2.2 (S.dir x a) := ha
  have hn := S.graph_normal_tan h hx
  have he := (S.target_at hx).koszul G.M ht (ell_tan _) hn
  rw [S.target_eq,S.push_dir ha,S.push_ell hx,S.push_normal h hx,S.connection_symbol,
    S.mixed hx ha hu,map_smul,smul_apply,S.normal_ell hx] at he
  change (C).M.K (atH (S.base x)) (S.dir x a) ell ((D).graphNormal x) = _ at he
  rw [(C).koszul h (S.base_mem hx) ht (ell_tan _) hn] at he
  rw [S.connection_dot ha,(D).graphW_eq hx]
  change _ = -flat ((D).connection (S.base x) (S.dir x a) ell)
    ((D).lift (atH (S.base x)) ((D).graphNormal x))
  rw [he,smul_eq_mul,div_eq_mul_inv]
  ring

lemma Z_geometric {x : V3} (hx : x ∈ S2) : S.Z x = (D).Z x := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  have hh {a : V3} (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
      S.Z x ⬝ᵥ a = (D).Z x ⬝ᵥ a := by
    rw [S.Z_dot ha,S.connection_eq h hx ha hu,Data.Z,add_dotProduct,smul_dotProduct,
      smul_eq_mul,tgrad_dot_tan ha,(D).radius_eq hx]
    change _ + _ / S.R x = _ + (1 / S.R x) * fderiv ℝ S.R x a
    ring
  exact tangent_ext F (S.Z_tan hx) ((D).Z_tan hx) (hh F.hux F.hu) (hh F.hvx F.hv)

lemma Z_eq (θ φ : ℝ) : S.Z (nVec θ φ) = (D).Z (nVec θ φ) :=
  S.Z_geometric h (nVec_dot_self _ _)

lemma divergence_eq (θ φ : ℝ) : divS S.Z θ φ = divS (D).Z θ φ :=
  divS_congr_S2 S.Z_C1 (D).Z_C1 (S.Z_eq h) θ φ

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
