module

public import NullPenrose.Uniformization.BondiRNPotential
public import NullPenrose.Uniformization.BondiTiltedFlux
public import NullPenrose.Uniformization.CZEnergy

/-!
# The differential of the spherical displacement

At the poles and at zero impact we use the same smooth functions of
the squared impact as in the Jacobi equations. The velocity of the
displacement with respect to squared impact is computed before any
choice of adapted frame.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

/-- The angular component of the generator in outgoing coordinates. -/
def direction (Z : Test θ) (r : ℝ) (x : V3) : V3 :=
  Cangle θ Z.a (Z.y x) r • x - Sangle θ Z.a (Z.y x) r • Z.b x

/-- Retarded time with its regular horizon normalization. -/
def retarded (Z : Test θ) (p : V3 → ℝ) (r : ℝ) (x : V3) :=
  p x - retard θ Z.a (Z.y x) r

lemma sub_sky (Z : Test θ) {x : V3} (hx : x ⬝ᵥ x = 1) : Sub θ Z.a (Z.y x) := by
  obtain ⟨x,rfl⟩ := Sky.point_of_unit hx
  obtain ⟨ω,_,rfl⟩ := exists_skyDomain_eq x
  exact Z.domain ω

lemma y_smooth (Z : Test θ) : ContDiff ℝ 2 Z.y :=
  (Calderon.dotBL.contDiff.comp Z.hb).clm_apply Z.hb

lemma y_fderiv (Z : Test θ) (x v : V3) :
    fderiv ℝ Z.y x v = 2 * (fderiv ℝ Z.b x v ⬝ᵥ Z.b x) := by
  have hb := (Z.hb.differentiable (by norm_num) x).hasFDerivAt
  have hd := (Calderon.dotBL.hasFDerivAt.comp x hb).clm_apply hb
  change fderiv ℝ (fun z => (Calderon.dotBL ∘ Z.b) z (Z.b z)) x v = _
  rw [hd.fderiv]
  change Z.b x ⬝ᵥ fderiv ℝ Z.b x v + fderiv ℝ Z.b x v ⬝ᵥ Z.b x = _
  rw [dotProduct_comm (Z.b x),two_mul]

lemma normal_derivative (Z : Test θ) {x v : V3} (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ x = 0) :
    fderiv ℝ Z.b x v ⬝ᵥ x = -(Z.b x ⬝ᵥ v) := by
  obtain ⟨u,rfl⟩ := Sky.point_of_unit hx
  have hb := (Z.hb.differentiable (by norm_num) (pt u)).hasFDerivAt
  have hd := (Calderon.dotBL.hasFDerivAt.comp (pt u) hb).clm_apply (hasFDerivAt_id (pt u))
  have he := Bondi.Rest.tangent_congr (G := fun _ => (0:ℝ))
    (fun w => Z.htan _ (pt_dot_self w)) hd.differentiableAt (differentiableAt_const _) hv
  rw [hd.fderiv,fderiv_const_apply] at he
  change Z.b (pt u) ⬝ᵥ v + fderiv ℝ Z.b (pt u) v ⬝ᵥ pt u = 0 at he
  linarith

section Sensitivity

variable {a y : ℝ} (h : Sub θ a y) (hr : a ≤ r)

include h hr

lemma Cangle_y : HasDerivAt (fun t => Cangle θ a t r)
    (-Sangle θ a y r * sensitivity θ a y r / 2) y := by
  have hp := mul_nonneg h.hy (sq_nonneg (arc θ a y r))
  have h₁ := (hasDerivAt_id' y).mul ((arc_y h hr).pow 2)
  refine ((cosine_diff hp).comp y h₁).congr_deriv ?_
  rw [← arc_sensitivity h hr,Sangle]
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

def SangleDy (θ : Voltage) (a y r : ℝ) :=
  arcDy θ a y r * sine (y * arc θ a y r ^ 2) +
    arc θ a y r ^ 2 * deriv sine (y * arc θ a y r ^ 2) * sensitivity θ a y r

lemma Sangle_y : HasDerivAt (fun t => Sangle θ a t r) (SangleDy θ a y r) y := by
  have h₀ := arc_y h hr
  have h₁ := (hasDerivAt_id' y).mul (h₀.pow 2)
  have ht := sine_smooth.differentiable (by norm_num)
  refine (h₀.mul ((ht _).hasDerivAt.comp y h₁)).congr_deriv ?_
  rw [SangleDy,← arc_sensitivity h hr]
  simp only [Function.comp_apply,Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

lemma Sangle_identity : 2 * y * SangleDy θ a y r =
    Cangle θ a y r * sensitivity θ a y r - Sangle θ a y r := by
  have hp := mul_nonneg h.hy (sq_nonneg (arc θ a y r))
  rw [SangleDy,Cangle,Sangle]
  linear_combination (sensitivity θ a y r) * sine_diff hp +
    sine (y * arc θ a y r ^ 2) * arc_sensitivity h hr

end Sensitivity

section Fixed

variable {x v : V3} (hx : x ⬝ᵥ x = 1) (hr : Z.a ≤ r)

include hx hr

lemma direction_smooth : ContDiffAt ℝ 2 (Function.uncurry (direction Z)) (r,x) := by
  have hz : ContDiffAt ℝ 2 (fun p : ℝ × V3 => (Z.y p.2,p.1)) (r,x) :=
    ((y_smooth Z).contDiffAt.comp _ contDiffAt_snd).prodMk contDiffAt_fst
  have h := sub_sky Z hx
  exact (((Cangle_smooth h hr).comp (r,x) hz).smul contDiffAt_snd).sub
    (((Sangle_smooth h hr).comp (r,x) hz).smul (Z.hb.contDiffAt.comp _ contDiffAt_snd))

lemma retarded_smooth {p : V3 → ℝ} (hp : Generates Z p) :
    ContDiffAt ℝ 2 (Function.uncurry (retarded Z p)) (r,x) := by
  have hz : ContDiffAt ℝ 2 (fun q : ℝ × V3 => (Z.y q.2,q.1)) (r,x) :=
    ((y_smooth Z).contDiffAt.comp _ contDiffAt_snd).prodMk contDiffAt_fst
  have hd := (retard_smooth (sub_sky Z hx) hr).comp (r,x) hz
  exact (((hp.1.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).contDiffAt.comp _ contDiffAt_snd)).sub
    hd

lemma direction_derivative (v : V3) :
    fderiv ℝ (direction Z r) x v = Cangle θ Z.a (Z.y x) r • v +
      ((-Sangle θ Z.a (Z.y x) r * sensitivity θ Z.a (Z.y x) r / 2) *
        (2 * (fderiv ℝ Z.b x v ⬝ᵥ Z.b x))) • x -
      (Sangle θ Z.a (Z.y x) r • fderiv ℝ Z.b x v +
        (SangleDy θ Z.a (Z.y x) r * (2 * (fderiv ℝ Z.b x v ⬝ᵥ Z.b x))) • Z.b x) := by
  have hy := ((y_smooth Z).differentiable (by norm_num) x).hasFDerivAt
  have hc := (Cangle_y (sub_sky Z hx) hr).comp_hasFDerivAt x hy
  have hs := (Sangle_y (sub_sky Z hx) hr).comp_hasFDerivAt x hy
  have hb := (Z.hb.differentiable (by norm_num) x).hasFDerivAt
  have hf := (hc.smul (hasFDerivAt_id x)).sub (hs.smul hb)
  unfold direction
  erw [hf.fderiv]
  simp only [sub_apply, add_apply, Function.comp_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,id_eq,smul_eq_mul,y_fderiv]

lemma retarded_derivative {p : V3 → ℝ} (hp : Generates Z p) (hv : v ⬝ᵥ x = 0) :
    fderiv ℝ (retarded Z p r) x v =
      Z.b x ⬝ᵥ v - sensitivity θ Z.a (Z.y x) r * (fderiv ℝ Z.b x v ⬝ᵥ Z.b x) := by
  have hy := ((y_smooth Z).differentiable (by norm_num) x).hasFDerivAt
  have hc := (retard_y (sub_sky Z hx) hr).comp_hasFDerivAt x hy
  have hf := (hp.1.differentiable (by norm_num) x).hasFDerivAt.sub hc
  unfold retarded
  erw [hf.fderiv]
  rw [sub_apply,smul_apply,smul_eq_mul,
    y_fderiv,hp.2 x hx v ((dotProduct_comm _ _).trans hv)]
  ring

end Fixed

end Exterior

end NullPenrose.ShearedFit.RN
