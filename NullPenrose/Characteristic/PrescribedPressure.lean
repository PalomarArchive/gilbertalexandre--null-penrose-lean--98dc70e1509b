module

public import NullPenrose.Characteristic.PrescribedNormal

/-!
# Expansion of a moving cut in the constructed spacetime

Differentiate the lift of the cut velocity. Its derivative splits into
the lifted ambient acceleration and the first jet of the frame. This
identifies the expansion traced on the spacetime cut with the graph
expansion in the optical variables.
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

def opticalMap (y : Event) : Event →L[ℝ] Spin := LinearMap.toContinuousLinearMap {
  toFun := (D).lift y
  map_add' := (D).lift_add y
  map_smul' r a := (D).lift_smul y a r
}

lemma opticalMap_apply (y a : Event) : C.opticalMap hc y a = (D).lift y a := rfl

lemma opticalMap_C2 : ContDiff ℝ 2 (C.opticalMap hc) :=
  contDiff_clm_apply_iff.mpr (D).lift_C2

lemma opticalMap_first (z : Base) (a b : Event) :
    fderiv ℝ (C.opticalMap hc) (atH z) a b = (D).liftJet z a b := by
  have hd := ((C.opticalMap_C2 hc).differentiable (by norm_num) _).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (Collar.line_deriv z a) (Collar.line_zero z a).symm
  simpa using (hd.clm_apply (hasDerivAt_const (0:ℝ) b)).unique ((D).lift_line z a b)

lemma sky_lift {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
    deriv ((D).liftedCurve x a) 0 =
      (D).lift (atH ((D).graph x)) ((A).accel x a) +
      (D).liftJet ((D).graph x) (cutDir C.S.T x a) (cutDir C.S.T x a) := by
  have hv := (A).velocity_deriv hx ha hu 0
  rw [Sky.velocity_zero,C.sky_dir] at hv
  have hd := ((C.opticalMap_C2 hc).differentiable (by norm_num)
    (atH ((D).graph x))).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by rw [gc_zero]; rfl)
  have ha' := ((A).push_accel hx ha hu).differentiableAt.hasDerivAt
  have he : (D).liftedCurve x a = fun t =>
      C.opticalMap hc ((A).cut (gc x a t)) ((A).velocity x a t) := by
    funext t
    rw [Sky.velocity,C.sky_dir,Data.liftedCurve,Collar.cutCurve,Collar.cutVelocity,
      show (D).T = C.S.T from rfl]
    change (D).lift _ _ = (D).lift ((A).cut _) _
    rfl
  have hc' := (hd.clm_apply ha').deriv
  simp only [Function.comp_apply,gc_zero,Sky.velocity_zero,C.sky_dir,C.opticalMap_first] at hc'
  rw [he]
  rw [hc',C.opticalMap_apply,show (A).cut x = atH ((D).graph x) from rfl,Sky.accel,add_comm]

lemma sky_form {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
    (A).form x a = (D).graphForm x a := by
  have hz := (D).graph_point hx
  have ht' : Tan ((D).graph x).2 (cutDir C.S.T x a) := ha
  have hn : Tan x ((D).graphNormal x) := (D).lower_tan (y := atH ((D).graph x)) hx _
  have hn' : Tan x ((D).N x) := by
    rw [← (D).normal_lift hx]
    exact (D).lift_tan (y := atH ((D).graph x)) hx _
  have hf : (D).liftedCurve x a 0 =
      (D).lift (atH ((D).graph x)) (cutDir C.S.T x a) := by
    rw [Data.liftedCurve,Collar.cutVelocity_zero,Collar.cutCurve,gc_zero]
    rfl
  rw [Sky.form,C.sky_normal hg ht h hc hx,C.sky_dir]
  change -(C.M.g (atH ((D).graph x)) _ _ + C.M.K (atH ((D).graph x)) _ _ _) = _
  rw [C.metric_eq hc hz,C.koszul hc hz ht' ht' hn,Data.metric,(D).normal_lift hx,
    Data.graphForm,Data.acceleration,hf,C.sky_lift hg ht h hc hx ha hu,Data.connection]
  simp only [flat_add,show ((D).graph x).2 = x from rfl,flat_proj hn',show (D).T = C.S.T from rfl]
  ring

theorem sky_pressure (θ φ : ℝ) : (A).pressure θ φ = (D).graphExpansion θ φ := by
  have F := frameS θ φ
  dsimp only [Sky.pressure,Data.graphExpansion]
  rw [C.sky_form hg ht h hc F.hxx F.hux F.hu,C.sky_form hg ht h hc F.hxx F.hvx F.hv,
    C.sky_radius hg ht h F.hxx]
  rfl

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
