module

public import NullPenrose.Characteristic.MaxwellEnergy

/-!
# Pullback of the spacetime field

Differentiating the pulled back two-form gives the three first terms
and six Hessian terms. The latter cancel by symmetry and skewness.
Stress commutes with the same coordinate change.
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

namespace EM

namespace TwoForm

variable (W : TwoForm) (P : Change)

def pulled (y : Event) : Form := LinearMap.toContinuousLinearMap {
  toFun a := (W.F (P.f y) (P.D y a)).comp (P.D y)
  map_add' := by intro a b; apply ContinuousLinearMap.ext; intro v; simp
  map_smul' := by intro r a; apply ContinuousLinearMap.ext; intro v; simp
}

def pull : TwoForm where
  F := W.pulled P
  smooth := by
    refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
    have hd := P.D_C3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    exact ((W.smooth.comp (P.smooth.of_le (by norm_num))).clm_apply
      (hd.clm_apply contDiff_const)).clm_apply (hd.clm_apply contDiff_const)
  skew _ _ _ := W.skew ..

lemma pull_eq (y a b : Event) :
    (W.pull P).F y a b = W.F (P.f y) (P.D y a) (P.D y b) := rfl

lemma pull_first (y a b c : Event) :
    (W.pull P).derivative y a b c =
      W.derivative (P.f y) (P.D y a) (P.D y b) (P.D y c) +
      W.F (P.f y) (P.H y a b) (P.D y c) + W.F (P.f y) (P.D y b) (P.H y a c) := by
  have hh := (W.smooth.differentiable (by norm_num) (P.f y)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (P.line y a) (by rw [affine_zero])
  have hm := (hh.clm_apply (P.line_derivative y a b)).clm_apply (P.line_derivative y a c)
  rw [← component_diff]
  exact (Gaussian.derivative (((W.pull P).component b c).of_le (by norm_num)) y a).unique
    (hm.congr_deriv (by simp only [Function.comp_apply,affine_zero,add_apply,derivative]))

theorem pull_exterior (y a b c : Event) :
    (W.pull P).exterior y a b c =
      W.exterior (P.f y) (P.D y a) (P.D y b) (P.D y c) := by
  have hs (u v : Event) : P.H y u v = P.H y v u :=
    P.smooth.contDiffAt.isSymmSndFDerivAt (by norm_num) u v
  rw [exterior,exterior,W.pull_first,W.pull_first,W.pull_first,hs a b,hs b c,hs c a,
    W.skew _ (P.H y b a),W.skew _ (P.H y c b),W.skew _ (P.H y a c)]
  ring

lemma pull_product (T : Tetrad) (y a b : Event) :
    (W.pull P).product T y a b =
      W.product (T.map (P.D y)) (P.f y) (P.D y a) (P.D y b) := rfl

lemma pull_stress (M : Raw) (T : Tetrad) {y a b : Event}
    (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :
    (W.pull P).stress (P.pullback M) T y a b =
      W.stress M (T.map (P.D y)) (P.f y) (P.D y a) (P.D y b) := by
  rw [stress,stress,P.metric M ha hb]
  rfl

variable {P W} {y : Event}

lemma ClosedAt.pullback (h : W.ClosedAt (P.f y)) (hp : P.At y) : (W.pull P).ClosedAt y := by
  intro a b c ha hb hc
  rw [pull_exterior]
  exact h _ _ _ (hp.tangent ha) (hp.tangent hb) (hp.tangent hc)

end TwoForm

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
