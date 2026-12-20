module

public import NullPenrose.Characteristic.PrescribedSky

/-!
# Cut normal and connection in the identity sky

Uniqueness of the conjugate null vector identifies the two normals.
The connection follows from the ambient Christoffel symbols and the
tangential derivatives of the radius and lapse.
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

lemma sky_normal {x : V3} (hx : x ∈ S2) : (A).normal x = (D).graphNormal x := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  have hn : Tan x ((D).graphNormal x) := (D).lower_tan (y := atH ((D).graph x)) hx _
  have hz : (D).graph x ∈ tube C.S.T := (D).graph_point hx
  have hw {w : V3} (hw : w ⬝ᵥ x = 0) :
      C.M.g (atH ((D).graph x)) ((D).graphNormal x) ((A).unitVector x w) = 0 := by
    rw [Sky.unitVector,map_smul,C.sky_dir,C.metric_eq hc hz]
    exact smul_eq_zero_of_right _ ((D).normal_orthogonal hx hw)
  symm
  refine normal_unique ((A).cutFrame_valid F) hn ?_ ?_ (hw F.hux) (hw F.hvx)
  · change C.M.g (atH ((D).graph x)) _ _ = _
    rw [C.metric_eq hc hz]
    exact (D).normal_null hx
  · change C.M.g (atH ((D).graph x)) _ ((A).outgoing x) = _
    rw [Sky.outgoing,C.sky_lapse hg ht h hx,one_smul,C.metric_eq hc hz]
    exact (D).normal_pair hx

lemma sky_connection {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) :
    (A).connection x ⬝ᵥ a = (D).graphW x ⬝ᵥ a := by
  have hd := Mobius.diff_on_sphere ((A).lapse_C5.differentiable (by norm_num) x)
    (differentiableAt_const (c := (1 : ℝ))) (fun _ hy => C.sky_lapse hg ht h hy) hx ha
  rw [fderiv_const_apply] at hd
  have hn : (A).unscaled x = (D).graphNormal x := by
    rw [← C.sky_normal hg ht h hc hx,Sky.normal,C.sky_lapse hg ht h hx,inv_one,one_smul]
  rw [Sky.connection_dot _ ha,hd,show (0 : V3 →L[ℝ] ℝ) a = 0 from rfl,zero_div,zero_sub,
    Sky.lower,C.sky_dir,hn,(D).graphW_eq hx]
  have ht' : Tan ((D).graph x).2 (cutDir C.S.T x a) := ha
  have hg' := (D).lower_tan (y := atH ((D).graph x)) hx ((D).N x)
  exact congrArg Neg.neg (C.koszul hc ((D).graph_point hx) ht' (ell_tan _) hg')

lemma sky_Z {x : V3} (hx : x ∈ S2) : (A).Z x = (D).Z x := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  have hh {a : V3} (ha : a ⬝ᵥ x = 0) : (A).Z x ⬝ᵥ a = (D).Z x ⬝ᵥ a := by
    have hd := Mobius.diff_on_sphere ((A).R_C5.differentiable (by norm_num) x)
      (C.S.size.differentiable (by norm_num) x) (fun _ hy => C.sky_radius hg ht h hy) hx ha
    rw [Sky.Z_dot _ ha,C.sky_connection hg ht h hc hx ha,Data.Z,add_dotProduct,smul_dotProduct,
      smul_eq_mul,tgrad_dot_tan ha,(D).radius_eq hx,hd,C.sky_radius hg ht h hx]
    change _ + _ / C.S.R x = _ + (1 / C.S.R x) * fderiv ℝ C.S.R x a
    ring
  exact tangent_ext F ((A).Z_tan hx) ((D).Z_tan hx) (hh F.hux) (hh F.hvx)

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
