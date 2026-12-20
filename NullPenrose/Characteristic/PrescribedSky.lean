module

public import NullPenrose.Characteristic.PrescribedConstraints

/-!
# Identity sky on a normalized chart

The last expansion fixes the lapse at one. The sky area computed
directly on the initial cut agrees with the original data.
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

lemma sky_angular (x v : V3) : (A).angular x v = v := by
  change fderiv ℝ id x v = v
  rw [fderiv_id,ContinuousLinearMap.id_apply]

lemma sky_dir (x v : V3) : (A).V x v = cutDir C.S.T x v := by
  rw [Sky.V,C.sky_angular]
  rfl

lemma sky_q {z : Base} (hz : z ∈ tube C.S.T) :
    (A).q z = tangentPart z.2 (C.S.q z) := by
  ext1 v
  apply Affine.Mobius.ext_dot
  intro u
  rw [Sky.q_pair,Sky.A,Sky.A,C.sky_angular,C.sky_angular]
  change C.M.g (atH z) (horizontal u) (horizontal v) = _
  rw [C.origin _ hz]
  simp [horizontal]

lemma sky_rate {z : Base} (hz : z ∈ tube C.S.T) :
    radial (A).q z = tangentPart z.2 (radial C.S.q z) := by
  ext1 v
  apply Affine.Mobius.ext_dot
  intro u
  rw [Sky.radial_q_pair,Sky.A,Sky.A,C.sky_angular,C.sky_angular]
  exact C.longitudinal hz (horizontal u) (horizontal v)

lemma sky_radius {x : V3} (hx : x ∈ S2) : (A).R x = C.S.R x := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  have hh := (A).round hx F.hux F.hux
  rw [F.hu,mul_one,Sky.q_pair,Sky.A,C.sky_angular] at hh
  have he := C.round hx F.hux F.hux
  rw [F.hu,mul_one] at he
  exact (sq_eq_sq₀ ((A).R_pos x).le (C.S.hR x hx).le).mp (hh.symm.trans he)

lemma sky_slope {x : V3} (hx : x ∈ S2) : (A).slope x = 1 := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have hz : (C.S.T (nVec θ φ),nVec θ φ) ∈ tube C.S.T :=
    ⟨hx,(C.S.hT _ hx).le,le_rfl⟩
  have F := axes_frame (θ,φ)
  have ht' (M : Endo) : Screen.tr (nVec θ φ) M = Matrix.trace (block (axes (θ,φ)) M) := by
    rw [Screen.tr_eq F,Matrix.trace,Fin.sum_univ_two]
    rfl
  rw [Sky.slope,C.sky_radius hg ht h hx,ht']
  change Matrix.trace (block (axes (θ,φ)) (radial (A).q (C.S.T (nVec θ φ),nVec θ φ))) / _ = _
  rw [C.sky_rate hg ht h hz,block_tangentPart F]
  exact div_eq_of_eq_mul (mul_pos (by norm_num) (C.S.hR _ hx)).ne'
    (by rw [one_mul]; exact C.S.normalized (θ,φ))

lemma sky_lapse {x : V3} (hx : x ∈ S2) : (A).lapse x = 1 := by
  rw [Sky.lapse_eq _ hx,C.sky_slope hg ht h hx,inv_one]

theorem sky_area : (C.segment hg ht h).geometry.aC = C.S.aC := by
  have he (ω : ℝ × ℝ) : skyBlock (A).normalized.S.q ω 0 = skyBlock C.S.q ω 0 := by
    change block (axes ω) ((A).screenData.screen.q (0,nVec ω.1 ω.2)) = _
    have hz : (0,nVec ω.1 ω.2) ∈ tube C.S.T :=
      ⟨nVec_dot_self _ _,le_rfl,(C.S.hT _ (nVec_dot_self _ _)).le⟩
    rw [(A).screenData.initial]
    change block (axes ω) ((A).q (0,nVec ω.1 ω.2)) = _
    rw [C.sky_q hg ht h hz,block_tangentPart (axes_frame ω)]
    rfl
  rw [← (A).area]
  simp only [ScreenMetric.aC,he]

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
