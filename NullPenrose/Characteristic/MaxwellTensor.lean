module

public import NullPenrose.Characteristic.LorentzCollar
public import NullPenrose.ShearedComplete.MaxwellFields

/-!
# Maxwell stress of an arbitrary spacetime two-form

The electromagnetic field is a skew covariant two-tensor on the
ambient cylinder. All four spacetime slots are retained. The stress
uses two contractions with the inverse metric in a null tetrad.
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

structure TwoForm where
  F : Event → Form
  smooth : ContDiff ℝ 2 F
  skew : ∀ y a b, F y a b = - F y b a

namespace TwoForm

variable (W : TwoForm)

lemma self (y a : Event) : W.F y a a = 0 := by linarith [W.skew y a a]

lemma component (a b : Event) : ContDiff ℝ 2 (fun y => W.F y a b) :=
  (W.smooth.clm_apply contDiff_const).clm_apply contDiff_const

def derivative (y a b c : Event) := fderiv ℝ W.F y a b c

lemma component_diff (y a b c : Event) :
    fderiv ℝ (fun z => W.F z b c) y a = W.derivative y a b c := by
  have hd := (W.smooth.differentiable (by norm_num) y).hasFDerivAt
  have h := (hd.clm_apply (hasFDerivAt_const b y)).clm_apply (hasFDerivAt_const c y)
  rw [h.fderiv]
  simp [derivative]

def exterior (y a b c : Event) :=
  W.derivative y a b c + W.derivative y b c a + W.derivative y c a b

def ClosedAt (y : Event) : Prop :=
  ∀ a b c, Tan y.2.2 a → Tan y.2.2 b → Tan y.2.2 c → W.exterior y a b c = 0

def product (T : Tetrad) (y a b : Event) := T.contract (W.F y a) (W.F y b)

lemma product_switch (T : Tetrad) (y a b : Event) :
    W.product T y a b = W.product T y b a := T.contract_symm ..

lemma product_linear (T : Tetrad) (y a : Event) : IsLinearMap ℝ (W.product T y a) := by
  constructor
  · intro b c
    rw [product,product,product,map_add]
    exact T.contract_add' ..
  · intro r b
    simp only [product,Tetrad.contract,map_smul,smul_apply,smul_eq_mul]
    ring

lemma product_linear' (T : Tetrad) (y b : Event) :
    IsLinearMap ℝ (fun a => W.product T y a b) := by
  rw [show (fun a => W.product T y a b) = W.product T y b from funext fun a =>
    W.product_switch T y a b]
  exact W.product_linear T y b

def stress (M : Raw) (T : Tetrad) (y a b : Event) : ℝ :=
  2 * (W.product T y a b - (M.g y a b / 4) * T.trace (W.product T y))

lemma stress_linear (M : Raw) (T : Tetrad) (y a : Event) :
    IsLinearMap ℝ (W.stress M T y a) := by
  constructor
  · intro b c
    simp only [stress,(W.product_linear T y a).map_add,map_add]
    ring
  · intro r b
    simp only [stress,(W.product_linear T y a).map_smul,map_smul,smul_eq_mul]
    ring

lemma stress_linear' (M : Raw) (T : Tetrad) (y b : Event) :
    IsLinearMap ℝ (fun a => W.stress M T y a b) := by
  rw [show (fun a => W.stress M T y a b) = W.stress M T y b from funext fun a => by
    rw [stress,stress,W.product_switch,M.symm]]
  exact W.stress_linear M T y b

variable {M : Raw} {T U : Tetrad} {y : Event} (h : T.Valid M y) (k : U.Valid M y)

include h k

lemma product_eq : W.product U y = W.product T y := by
  funext a b
  exact h.pair_eq k (W.F y a).toLinearMap.isLinear (W.F y b).toLinearMap.isLinear

theorem stress_eq : W.stress M U y = W.stress M T y := by
  funext a b
  rw [stress,stress,W.product_eq h k,h.trace_eq k (W.product_linear' T y) (W.product_linear T y)]

end TwoForm

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
