module

public import NullPenrose.ShearedComplete.MaxwellRotation
public import NullPenrose.Characteristic.ShearedInvariant

/-!
# The Maxwell current under a Lorentz change of affine sections
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

namespace Gauge

open Observer

variable (O : Observer)

def pushed (F : ℝ → V3 → V3) (s : ℝ) (y : V3) := O.push (uncurry F) (s,y)

def ds (F : ℝ → V3 → V3) (s : ℝ) (x : V3) :=
  fderiv ℝ (uncurry F) (s,x) (1,0)

variable {F : ℝ → V3 → V3}

theorem push_y (F : ℝ → V3 → V3) {x : V3} (hx : x ∈ S2) (s : ℝ) :
    pushed O F s (O.y x) = O.U x (F (s / O.f x) x) := by
  simp only [pushed,push,back,O.xy hx,Function.uncurry]

theorem push_C1 (hF : ContDiff ℝ 2 (uncurry F)) (s : ℝ) :
    ContDiff ℝ 1 (pushed O F s) :=
  (O.push_C1 (hF.of_le (by norm_num))).comp ((contDiff_const (c := s)).prodMk contDiff_id)

lemma split (hF : ContDiff ℝ 2 (uncurry F)) (t c : ℝ) (x d : V3) :
    fderiv ℝ (uncurry F) (t,x) (-c,d) = fderiv ℝ (F t) x d - c • ds F t x := by
  have hd : HasFDerivAt (fun u : V3 => (t,u))
      ((0 : V3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V3)) x :=
    (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have hp : HasFDerivAt (F t) _ x :=
    ((hF.differentiable (by norm_num) _).hasFDerivAt.comp x hd)
  rw [hp.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    zero_apply,ContinuousLinearMap.id_apply,ds,← map_smul,← map_sub]
  simp

theorem pair_derivative (hF : ContDiff ℝ 2 (uncurry F)) (s : ℝ) {x d : V3}
    (hx : x ⬝ᵥ x = 1) (hd : d ⬝ᵥ x = 0) (hu : d ⬝ᵥ d = 1) :
    fderiv ℝ (pushed O F s) (O.y x) ((O.f x)⁻¹ • O.U x d) ⬝ᵥ O.U x d +
      pushed O F s (O.y x) ⬝ᵥ O.dU x d d =
    fderiv ℝ (uncurry F) (s / O.f x,x) (-(s / O.f x * (O.b x ⬝ᵥ d)),d) ⬝ᵥ d := by
  have hl := hasDerivAt_dot (((push_C1 O hF s).differentiable one_ne_zero
    _).hasFDerivAt.comp_hasDerivAt 0 (O.direction_gc hx hd))
    (differentiate_gc (O.applied_C1 d) x d)
  have hr := hasDerivAt_dot ((hF.differentiable (by norm_num)
    _).hasFDerivAt.comp_hasDerivAt 0 ((O.time_gc s hx hd).prodMk (hasDerivAt_gc_zero x d)))
    (hasDerivAt_const (0:ℝ) d)
  simp only [Function.comp_apply,Function.uncurry,gc_zero,dotProduct_zero,add_zero] at hl hr
  refine hl.unique (hr.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  have ht := gc_unit hx hu ((dotProduct_comm _ _).trans hd) t
  dsimp
  rw [push_y O F ht,O.orthogonal ht]

theorem tangent_pair (hF : ContDiff ℝ 2 (uncurry F)) (s : ℝ) {x d : V3}
    (hx : x ⬝ᵥ x = 1) (hd : d ⬝ᵥ x = 0) (hu : d ⬝ᵥ d = 1)
    (ht : F (s/O.f x) x ⬝ᵥ x = 0) :
    let t := s / O.f x
    fderiv ℝ (pushed O F s) (O.y x) (O.U x d) ⬝ᵥ O.U x d =
      O.f x * (fderiv ℝ (F t) x d ⬝ᵥ d - t * (O.b x ⬝ᵥ d) * (ds F t x ⬝ᵥ d) -
        F t x ⬝ᵥ O.b x + (O.b x ⬝ᵥ d) * (F t x ⬝ᵥ d)) := by
  have h := pair_derivative O hF s hx hd hu
  rw [push_y O F hx,O.derivative_eq hx hd hd,← O.normal hx, dotProduct_add,
    dotProduct_smul,O.orthogonal hx,O.orthogonal hx,ht,smul_zero,add_zero,O.normal hx,Observer.Q,hu,
    one_smul,dotProduct_sub,dotProduct_smul,map_smul,smul_dotProduct,
    split hF,sub_dotProduct,smul_dotProduct] at h
  simp only [smul_eq_mul] at h
  dsimp only
  have hh := congrArg (fun z => O.f x * z) h
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ (O.fpos x).ne'] at hh
  linarith

theorem divergence (hF : ContDiff ℝ 2 (uncurry F)) (s : ℝ) (η : Angle)
    (ht : F (s / O.factor η) (n (O.source η)) ⬝ᵥ n (O.source η) = 0) :
    let x := n (O.source η)
    let t := s / O.factor η
    divZS (pushed O F) s η =
      O.factor η * (divZS F t (O.source η) - O.b x ⬝ᵥ F t x - t * (O.b x ⬝ᵥ ds F t x)) := by
  let ω := O.source η
  let x := n ω
  let t := s / O.f x
  let u := axes ω 0
  let v := axes ω 1
  have hf : Frame u v x := axes_frame ω
  have hU : Frame (O.U x u) (O.U x v) (O.y x) := Lift.frame O.unit O.t hf
  have hy : O.y x = n η := O.y_eq η
  have hx := hf.hxx
  have hs : divZS F t ω = divA (F t) x := divS_eq_divA _ _ _
  change divS (pushed O F s) η.1 η.2 = O.f x * (divZS F t ω -
    O.b x ⬝ᵥ F t x - t * (O.b x ⬝ᵥ ds F t x))
  rw [hs,divS_eq_divA,← show n η = nVec η.1 η.2 from rfl,← hy,hU.divA_eq,hf.divA_eq,
    tangent_pair O hF s hx hf.hux hf.hu ht,tangent_pair O hF s hx hf.hvx hf.hv ht,
    hf.dot_eq (O.b x) (ds F t x), hf.dot_eq (O.b x) (F t x),O.btan hx,
    dotProduct_comm (F (s/O.f x) x) (O.b x)]
  dsimp only [t]
  rw [hf.dot_eq (O.b x) (F (s/O.f x) x),O.btan hx]
  ring

end Gauge

end Maxwell

end RN


end

end NullPenrose.ShearedFit
