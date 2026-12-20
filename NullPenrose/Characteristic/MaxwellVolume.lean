module

public import NullPenrose.Characteristic.TetradAlternating

/-!
# Hodge dual from the inverse metric and oriented four-volume

Fix orientation by a normalized tetrad. The two inverse metric
contractions used in the Hodge operator are independent of that choice
of basis.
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

variable (W : TwoForm) (S T : Tetrad) (M : Raw) (y a b : Event)

def raised (i j : Event) :=
  T.contract (S.vol M y a b i) (W.F y j)

lemma raised_linear (i : Event) : IsLinearMap ℝ (W.raised S T M y a b i) := by
  constructor
  · intro c d
    rw [raised,raised,raised,map_add]
    exact T.contract_add' ..
  · intro r c
    simp only [raised,Tetrad.contract,map_smul,smul_apply,smul_eq_mul]
    ring

lemma raised_linear' (j : Event) :
    IsLinearMap ℝ (fun i => W.raised S T M y a b i j) := by
  constructor
  · intro c d
    simp only [raised,Tetrad.contract,(S.vol_before M y a b _).map_add]
    ring
  · intro r c
    simp only [raised,Tetrad.contract,(S.vol_before M y a b _).map_smul,smul_eq_mul]
    ring

def star := T.trace (W.raised S T M y a b) / 2

def dual := W.star S S M y a b

variable {S T M y}

lemma dual_eq (hs : S.Valid M y) (ht : T.Valid M y) :
    W.dual S M y a b = W.star S T M y a b := by
  have hh : W.raised S S M y a b = W.raised S T M y a b := by
    funext i j
    exact (hs.pair_eq ht (S.vol_last M y a b i) (W.F y j).toLinearMap.isLinear).symm
  rw [dual,star,star,hh,hs.trace_eq ht (W.raised_linear' S T M y a b)
    (W.raised_linear S T M y a b)]

lemma minors (hs : S.Valid M y) (ht : T.Valid M y) :
    W.dual S M y a b =
      S.vol M y a b T.u T.v * W.F y T.u T.v - S.vol M y a b T.l T.n * W.F y T.l T.n -
      S.vol M y a b T.l T.u * W.F y T.n T.u - S.vol M y a b T.l T.v * W.F y T.n T.v -
      S.vol M y a b T.n T.u * W.F y T.l T.u - S.vol M y a b T.n T.v * W.F y T.l T.v := by
  rw [W.dual_eq a b hs ht]
  simp only [star,Tetrad.trace,raised,Tetrad.contract,W.self,S.dup34,
    W.skew y T.n T.l,W.skew y T.u T.l,W.skew y T.v T.l,W.skew y T.v T.u,
    W.skew y T.u T.n,W.skew y T.v T.n,S.swap34 M y a b T.n T.l,
    S.swap34 M y a b T.u T.l,S.swap34 M y a b T.v T.l,S.swap34 M y a b T.v T.u,
    S.swap34 M y a b T.u T.n,S.swap34 M y a b T.v T.n]
  ring

end TwoForm

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
