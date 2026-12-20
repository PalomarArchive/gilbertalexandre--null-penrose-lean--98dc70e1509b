module

public import NullPenrose.Uniformization.FGIntrinsicRigidity

/-!
# Normal data under a finite observer change

Apply the change of sections twice, first in the boost and then in
returning to a common affine gauge. The terms in the mixed stress
contraction combine quadratically and the normal connection changes by
the differential of the logarithmic scale. The calculation is extended to
the endpoints by continuity of the geometric stress components.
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

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


open AngularFlow NullPenrose.ShearedFit.Tensor Optics

namespace Reboost

lemma gram_compose (X : ShearRay) (s : ℝ) (b c J : Plane) (e : ℝ) :
    Tilt.energy X (c-b) s (Tilt.current X b s J) (Tilt.energy X b s J e) =
      Tilt.energy X c s J e := by
  simp only [Tilt.energy,Tilt.gram,Tilt.P_current,P_sub,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,smul_eq_mul,dotProduct_comm (Momentum.P _ c) (Momentum.P _ b)]
  ring

lemma gram_scale_pair (M : M2) (v w : Plane) {f : ℝ} (hf : 0 < f) (a : ℝ) :
    Tilt.gram (f • Turn.matrix a M) (Turn.vec a v) (Turn.vec a w) =
      Tilt.gram M v w / f^2 := by
  rw [Tilt.gram,Tilt.gram,P_scale,P_scale,Turn.vec_P,Turn.vec_P,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    Observer.turn_dot,Matrix.det_smul,Fintype.card_fin,Turn.matrix,det_conj_rot]
  simp only [div_eq_mul_inv,mul_inv,← inv_pow]
  field_simp

lemma gram_left (M : M2) (v w : Plane) (r : ℝ) :
    Tilt.gram M (r • v) w = r * Tilt.gram M v w := by
  rw [Tilt.gram,Tilt.gram,P_smul,smul_dotProduct,smul_eq_mul,mul_div_assoc]

lemma gram_right (M : M2) (v w : Plane) (r : ℝ) :
    Tilt.gram M v (r • w) = r * Tilt.gram M v w := by
  rw [Tilt.gram,Tilt.gram,P_smul,dotProduct_smul,smul_eq_mul,mul_div_assoc]

lemma scaled_energy (X : ShearRay) (s : ℝ) (b J : Plane) (e : ℝ) {f : ℝ}
    (hf : 0 < f) (a : ℝ) :
    Tilt.energy (Tilt.ray hf a X) (f • Turn.vec a b) s (Turn.vec a J) e =
      Tilt.energy X b (s/f) J e := by
  rw [Tilt.energy,Tilt.energy,Tilt.matrix,gram_right,gram_left,gram_right,
    gram_scale_pair _ _ _ hf,gram_scale_pair _ _ _ hf]
  change e - _ + s ^ 2 * (X.j (s/f) / f ^ 2) * _ = _
  field_simp

variable (O : Observer) (S : Physical) (η : ℝ × ℝ)

/-- Boosting a null frame and then returning to a common choice of
sections gives the same mixed stress contraction as going directly to
those sections. -/
lemma stress_interior {B C : V3 → V3}
    (hc : Momentum.project (axes η) (C (Observer.n η)) = O.factor η • Turn.vec (O.angle η)
      (Momentum.project (axes (O.source η)) (B (Observer.n (O.source η))) - O.shift (O.source η)))
    {s : ℝ} (hs : s ∈ Ioo 0 ((O.physical S).X η).T) :
    (O.physical S).shiftE C (s,Observer.n η) = S.shiftE B (O.back (s,Observer.n η)) := by
  have hi := Ioo_subset_Icc_self hs
  have he := O.segment S.toPolar η hi
  rw [O.back_eq]
  change (O.physical S).shiftE C (s,nVec η.1 η.2) =
    S.shiftE B (s / O.factor η,nVec (O.source η).1 (O.source η).2)
  rw [(O.physical S).shiftE_eq η C hi,S.shiftE_eq _ B he,(O.physical S).J_eq η hs]
  change Tilt.energy (Tilt.ray (O.pos η) (O.angle η) (S.X (O.source η)))
    (Momentum.project (axes η) (C (Observer.n η))) s
    (components (Function.curry (O.J S)) η s) (O.e S (s,Observer.n η)) = _
  rw [hc,O.J_eq S η hi,O.e_eq S η hi,scaled_energy,gram_compose]
  rfl

lemma stress {B C : V3 → V3}
    (hc : Momentum.project (axes η) (C (Observer.n η)) = O.factor η • Turn.vec (O.angle η)
      (Momentum.project (axes (O.source η)) (B (Observer.n (O.source η))) - O.shift (O.source η)))
    {s : ℝ} (hs : s ∈ Icc 0 ((O.physical S).X η).T) :
    (O.physical S).shiftE C (s,Observer.n η) = S.shiftE B (O.back (s,Observer.n η)) := by
  have hp : Continuous (fun t : ℝ => (t,Observer.n η)) := continuous_id.prodMk continuous_const
  have h₁ := ((O.physical S).shiftE_cont (continuous_const (y := C (Observer.n η)))).comp hp
  have h₂ := (S.shiftE_cont (continuous_const (y := B (O.x (Observer.n η))))).comp (O.back_C2.continuous.comp hp)
  rw [← closure_Ioo ((O.physical S).X η).hT.ne] at hs
  refine closure_minimal (s := Ioo 0 ((O.physical S).X η).T) ?_ (isClosed_eq h₁ h₂) hs
  exact fun _ ht => stress_interior O S η hc ht

lemma dx_tangent (x : Sph) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    fderiv ℝ O.x (pt x) v ⬝ᵥ O.x (pt x) = 0 := by
  rw [dotProduct_comm]
  exact (celestial O).symm.tangent x v ((dotProduct_comm _ _).trans hv)

lemma dy_dx (x : Sph) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    fderiv ℝ O.y (O.x (pt x)) (fderiv ℝ O.x (pt x) v) = v := by
  have h := congrArg (fun M : End3 => M v) ((celestial O).symm.frame_cancel x)
  dsimp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h
  rw [Diffeo.frame_tangent _ ((dotProduct_comm _ _).trans hv),
    Diffeo.frame_tangent _ ((celestial O).symm.tangent _ _ ((dotProduct_comm _ _).trans hv))] at h
  exact h

lemma push_dot (x : Sph) {v : V3} (hv : v ⬝ᵥ pt x = 0) (w : V3) :
    let u := O.x (pt x)
    (O.f u • O.U u w) ⬝ᵥ v = w ⬝ᵥ fderiv ℝ O.x (pt x) v := by
  have hu := O.xp (pt_dot_self x)
  have hd := dy_dx O x hv
  rw [O.dy hu (dx_tangent O x hv)] at hd
  dsimp only
  conv_lhs =>
    arg 2
    rw [← hd]
  rw [smul_dotProduct,dotProduct_smul,O.orthogonal hu,smul_eq_mul,smul_eq_mul,
    mul_inv_cancel_left₀ (O.fpos _).ne']

lemma scale_smooth {r : V3 → ℝ} (hr : ContDiff ℝ 1 r) : ContDiff ℝ 1 (O.scale r) :=
  (O.f_C1.mul hr).comp (O.x_C2.of_le (by norm_num))

lemma scale_positive {r : V3 → ℝ} (hr : ∀ y : Sph, 0 < r (pt y)) (x : Sph) :
    0 < O.scale r (pt x) := mul_pos (O.fpos _) (hr ((celestial O).φ.symm x))

lemma back_dot {r : V3 → ℝ} (hr : ContDiff ℝ 1 r) (h : ∀ y : Sph, 0 < r (pt y))
    (x : Sph) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    backShift (O.scale r) (pt x) ⬝ᵥ v =
      (backShift r (O.x (pt x)) - O.b (O.x (pt x))) ⬝ᵥ fderiv ℝ O.x (pt x) v := by
  have ht := dx_tangent O x hv
  have hf := O.f_C1.differentiable one_ne_zero (O.x (pt x))
  have hg := hr.differentiable one_ne_zero (O.x (pt x))
  have hx := O.x_C2.differentiable (by norm_num) (pt x)
  have hd := ((hf.hasFDerivAt.mul hg.hasFDerivAt).comp (pt x) hx.hasFDerivAt).fderiv
  have hp : 0 < r (O.x (pt x)) := h ((celestial O).φ.symm x)
  have hq := O.fpos (O.x (pt x))
  simp only [backShift,sub_dotProduct,smul_dotProduct,smul_eq_mul,tgrad_dot_tan hv,
    tgrad_dot_tan ht]
  change -((O.f _ * r _)⁻¹) * fderiv ℝ ((O.f * r) ∘ O.x) _ _ = _
  rw [hd,ContinuousLinearMap.comp_apply]
  simp only [add_apply,smul_apply,smul_eq_mul,
    O.df (O.xp (pt_dot_self x)) ht]
  field_simp
  ring

lemma back_components {r : V3 → ℝ} (hr : ContDiff ℝ 1 r) (h : ∀ y : Sph, 0 < r (pt y)) :
    Momentum.project (axes η) (backShift (O.scale r) (Observer.n η)) =
      O.factor η • Turn.vec (O.angle η)
        (Momentum.project (axes (O.source η)) (backShift r (Observer.n (O.source η))) -
          O.shift (O.source η)) := by
  have he : Momentum.project (axes η) (backShift (O.scale r) (Observer.n η)) =
      Momentum.project (axes η) (O.f (O.x (Observer.n η)) • O.U (O.x (Observer.n η))
        (backShift r (O.x (Observer.n η)) - O.b (O.x (Observer.n η)))) := by
    ext i
    have hi : axes η i ⬝ᵥ pt (skyPt η) = 0 := Screen.tangent (axes_frame η) i
    exact (back_dot O hr h (skyPt η) hi).trans (push_dot O (skyPt η) hi _).symm
  rw [he,O.x_eq,project_smul,O.project_eq,project_sub]
  rfl

lemma stress_scale {r : V3 → ℝ} (hr : ContDiff ℝ 1 r) (h : ∀ y : Sph, 0 < r (pt y))
    (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (O.physical S) x)) :
    (O.physical S).shiftE (backShift (O.scale r)) (s,pt x) =
      S.shiftE (backShift r) (s / O.f (O.x (pt x)),O.x (pt x)) := by
  obtain ⟨w,hw⟩ := represents x
  rw [time_eq _ hw] at hs
  rw [← hw]
  exact stress O S w (back_components O w hr h) hs

lemma unboost_time (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (O.physical S) x)) :
    s / O.f (O.x (pt x)) ∈ Icc 0 (time S ((celestial O).φ.symm x)) := by
  change s ∈ Icc 0 (O.f (O.x (pt x)) * S.T (O.x (pt x))) at hs
  exact ⟨div_nonneg hs.1 (O.fpos _).le,(div_le_iff₀ (O.fpos _)).mpr (by
    rw [mul_comm]
    exact hs.2)⟩

lemma connection_dot {r : V3 → ℝ} (hr : ContDiff ℝ 1 r) (h : ∀ y : Sph, 0 < r (pt y))
    (x : Sph) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    (connection (O.physical S) x 0 - backShift (O.scale r) (pt x)) ⬝ᵥ v =
      (connection S ((celestial O).φ.symm x) 0 - backShift r (O.x (pt x))) ⬝ᵥ
        fderiv ℝ O.x (pt x) v := by
  have he : (O.physical S).W 0 (pt x) =
      O.f (O.x (pt x)) • O.U (O.x (pt x)) (S.W 0 (O.x (pt x)) - O.b (O.x (pt x))) := by
    simp only [Observer.physical,Function.curry,Observer.W,Observer.push,Physical.shiftW,
      Observer.back,zero_div,zero_smul,add_zero]
  have ht : fderiv ℝ O.x (pt x) v ⬝ᵥ pt ((celestial O).φ.symm x) = 0 := dx_tangent O x hv
  rw [sub_dotProduct,sub_dotProduct,back_dot O hr h x hv,connection,connection,
    tproj_dot_tan hv,tproj_dot_tan ht,he,push_dot O x hv,sub_dotProduct,sub_dotProduct]
  change _ = S.W 0 (O.x (pt x)) ⬝ᵥ _ - _
  ring

end Reboost
end Rest

end NullPenrose.Uniformization.FG
end
