module

public import NullPenrose.Characteristic.MaxwellTensor

/-!
# Null contractions of Maxwell stress

The transverse radiation components cancel from the three constrained
entries. No condition is placed on the field in the incoming direction.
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

variable (W : TwoForm) {M : Raw} {T : Tetrad} {y : Event} (h : T.Valid M y)

lemma invariant (T : Tetrad) (y : Event) :
    T.trace (W.product T y) = 2 * (W.F y T.u T.v ^ 2 - W.F y T.l T.n ^ 2) -
      4 * (W.F y T.l T.u * W.F y T.n T.u + W.F y T.l T.v * W.F y T.n T.v) := by
  simp only [Tetrad.trace,product,Tetrad.contract,W.self,W.skew y T.n T.l,
    W.skew y T.u T.l,W.skew y T.v T.l,W.skew y T.v T.u,W.skew y T.u T.n,W.skew y T.v T.n]
  ring

include h

lemma ll : W.stress M T y T.l T.l =
    2 * (W.F y T.l T.u ^ 2 + W.F y T.l T.v ^ 2) := by
  rw [stress,h.ll]
  simp only [product,Tetrad.contract,W.self]
  ring

lemma ln : W.stress M T y T.l T.n = W.F y T.l T.n ^ 2 + W.F y T.u T.v ^ 2 := by
  rw [stress,h.ln,W.invariant]
  simp only [product,Tetrad.contract,W.self,W.skew y T.n T.l]
  ring

lemma lu : W.stress M T y T.l T.u = 2 * (W.F y T.l T.n * W.F y T.l T.u +
    W.F y T.u T.v * W.F y T.l T.v) := by
  rw [stress,h.lu]
  simp only [product,Tetrad.contract,W.self,W.skew y T.u T.l]
  ring

lemma lv : W.stress M T y T.l T.v = 2 * (W.F y T.l T.n * W.F y T.l T.v -
    W.F y T.u T.v * W.F y T.l T.u) := by
  rw [stress,h.lv]
  simp only [product,Tetrad.contract,W.self,W.skew y T.v T.l,W.skew y T.v T.u]
  ring

lemma square (r s : ℝ) :
    W.stress M T y T.l T.n -
      (r * W.stress M T y T.l T.u + s * W.stress M T y T.l T.v) +
      W.stress M T y T.l T.l / 2 * (r^2+s^2) =
      (W.F y T.l T.n - (r * W.F y T.l T.u + s * W.F y T.l T.v))^2 +
      (W.F y T.u T.v + (s * W.F y T.l T.u - r * W.F y T.l T.v))^2 := by
  rw [W.ll h,W.ln h,W.lu h,W.lv h]
  ring

end TwoForm

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
