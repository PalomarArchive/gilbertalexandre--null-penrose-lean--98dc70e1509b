module

public import NullPenrose.Characteristic.GaussianJet

/-!
# Horizon values and transverse derivatives

The time and radius normalize the terminal sky. The torsion and transverse
fundamental form come directly from the first transverse derivative. The
off-sheet metric is arbitrary. The two gauge identities below are the
Gaussian-null condition at first order and affine parametrization.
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

structure Chart where
  S : ScreenMetric
  M : Raw
  origin : ∀ z ∈ tube S.T, ∀ a b, M.g (atH z) a b =
    -(a.1 * b.2.1 + a.2.1 * b.1) + tangentPart z.2 (S.q z) b.2.2 ⬝ᵥ a.2.2
  adapted : ∀ z ∈ tube S.T, ∀ b, M.d (atH z) other other b = 0
  affine : ∀ z ∈ tube S.T, M.d (atH z) other ell ell = 0
  torsion_C2 : ContDiff ℝ 2 M.torsion
  transverse_C2 : ContDiff ℝ 2 M.transverse

lemma decomp (a : Event) : a = a.1 • ell + a.2.1 • other + horizontal a.2.2 := by
  simp [ell, other, horizontal]

namespace Chart

variable (C : Chart) (h : C.S.NullConvergence)

def P (z : Base) : Endo :=
  let I := (C.S.coframe h).polar.inv z
  (dual I).comp ((C.M.transverse z).comp I)

lemma P_C2 : ContDiff ℝ 2 (C.P h) :=
  let hi := (C.S.coframe h).polar.inv_C2
  (smooth_dual hi).clm_comp (C.transverse_C2.clm_comp hi)

def data : Horizon.Data := C.S.collar h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h)

local notation "D" => C.data h

lemma screen_eq {z : Base} (hz : z ∈ tube C.S.T) :
    tangentPart z.2 (C.S.q z) = (dual ((D).frameE z)).comp ((D).frameE z) := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  let ω := (θ,φ)
  have he := (D).frameE_plane (z := (s,nVec θ φ)) hz.1
  refine map_ext (axes_frame ω) (plane_project hz.1 _) (plane_comp (plane_dual he) he) ?_
  rw [block_tangentPart (axes_frame ω), block_comp (axes_frame ω) _ _ (fun _ => he.tangent _),
    block_dual]
  change skyBlock C.S.q ω s = _
  rw [← C.S.collar_screen h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h) ω hz.2]
  exact ((D).screen_matrix ω s).trans (by rw [← (D).frame_block]; rfl)

lemma metric_eq {z : Base} (hz : z ∈ tube C.S.T) (a b : Event) :
    C.M.g (atH z) a b = (D).metric (atH z) a b := by
  rw [C.origin z hz, C.screen_eq h hz, (D).metric_origin, ContinuousLinearMap.comp_apply, dual_dot]

lemma transShape_dot {z : Base} (hz : z ∈ tube C.S.T) {v w : V3}
    (hv : v ⬝ᵥ z.2 = 0) (hw : w ⬝ᵥ z.2 = 0) :
    (D).transShape z ((D).frameE z v) ⬝ᵥ (D).frameE z w =
      C.M.d (atH z) other (horizontal v) (horizontal w) / 2 := by
  have he := (D).frameE_plane (z := z) hz.1
  rw [Data.transShape, tangentPart_apply, Screen.proj_eq (he.tangent _),
    tproj_dot_tan (he.tangent _), smul_apply, add_apply, smul_dotProduct, add_dotProduct,
    dual_dot, smul_eq_mul]
  have hP (v w : V3) (hv : v ⬝ᵥ z.2 = 0) (hw : w ⬝ᵥ z.2 = 0) :
      (D).P z ((D).frameE z v) ⬝ᵥ (D).frameE z w =
        C.M.d (atH z) other (horizontal v) (horizontal w) / 2 := by
    change dual ((D).invE z) (C.M.transverse z ((D).invE z ((D).frameE z v))) ⬝ᵥ _ = _
    rw [dual_dot, (D).inv_frame hz hv, (D).inv_frame hz hw, dotProduct_comm, C.M.transverse_dot]
  rw [hP v w hv hw, hP w v hw hv, C.M.d_symm _ _ (horizontal w)]
  ring

lemma transverse_d {z : Base} (hz : z ∈ tube C.S.T) (a b : Event) :
    C.M.d (atH z) other a b =
      a.1 * (2 * (C.M.torsion z ⬝ᵥ b.2.2)) + b.1 * (2 * (C.M.torsion z ⬝ᵥ a.2.2)) +
      C.M.d (atH z) other (horizontal a.2.2) (horizontal b.2.2) := by
  have hl (u v : Event) (r : ℝ) :
      C.M.d (atH z) other (r • u) v = r * C.M.d (atH z) other u v := by
    simp [Raw.d]
  have ha (u v w : Event) :
      C.M.d (atH z) other (u+v) w = C.M.d (atH z) other u w + C.M.d (atH z) other v w := by
    simp [Raw.d]
  have hf (u v : Event) :
      C.M.d (atH z) other u v = u.1 * C.M.d (atH z) other ell v +
        C.M.d (atH z) other (horizontal u.2.2) v := by
    conv_lhs => rw [decomp u]
    rw [ha, ha, hl, hl, C.adapted z hz, mul_zero, add_zero]
  rw [hf a b, C.M.d_symm _ _ ell b, hf b ell, C.affine z hz,
    C.M.d_symm _ _ (horizontal a.2.2) b, hf b (horizontal a.2.2), C.M.d_symm _ _ (horizontal b.2.2),
    C.M.d_symm _ _ (horizontal b.2.2), C.M.torsion_dot, C.M.torsion_dot]
  ring

lemma metric_transverse {z : Base} (hz : z ∈ tube C.S.T) {a b : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) :
    C.M.d (atH z) other a b = fderiv ℝ (fun y => (D).metric y a b) (atH z) other := by
  rw [C.transverse_d hz, (D).metric_diff, (D).lift_origin, (D).lift_origin]
  have he : foot other = 0 := rfl
  simp only [Data.liftJet, he, map_zero, zero_apply, zero_add, horizontal, Collar.Fields.flat,
    zero_mul, zero_add, neg_zero, add_dotProduct, smul_dotProduct, smul_eq_mul,
    C.transShape_dot h hz ha hb, C.transShape_dot h hz hb ha, (D).w_dot hz ha, (D).w_dot hz hb]
  rw [C.M.d_symm _ _ (0,0,b.2.2)]
  change _ = (1:ℝ) * _ + (2 * 1 * a.1) * (C.M.torsion z ⬝ᵥ b.2.2) +
    (1 * _ + (2 * 1 * b.1) * (C.M.torsion z ⬝ᵥ a.2.2))
  ring

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
