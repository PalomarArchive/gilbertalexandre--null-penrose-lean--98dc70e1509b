module

public import NullPenrose.Characteristic.MaxwellPullback

/-!
# Metric volume in a null tetrad

The determinant of the four tangent components defines an alternating
four-form. Any other normalized null tetrad has signed volume one,
because its Gram matrix is unchanged.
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

namespace Tetrad

abbrev Square := Matrix (Fin 4) (Fin 4) ℝ

def eta : Square := !![0,-1,0,0; -1,0,0,0; 0,0,1,0; 0,0,0,1]

lemma eta_sq : eta * eta = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta,Matrix.mul_apply,Fin.sum_univ_four]

lemma eta_ne : eta.det ≠ 0 := by
  have hh := congrArg Matrix.det eta_sq
  rw [Matrix.det_mul,Matrix.det_one] at hh
  exact left_ne_zero_of_mul_eq_one hh

variable (T : Tetrad) (M : Raw) (y : Event)

def coords (a : Event) : Fin 4 → ℝ :=
  ![-M.g y a T.n,-M.g y a T.l,M.g y a T.u,M.g y a T.v]

lemma coords_add (a b : Event) :
    T.coords M y (a+b) = T.coords M y a + T.coords M y b := by
  ext i
  fin_cases i <;> simp [coords,add_comm]

lemma coords_smul (r : ℝ) (a : Event) :
    T.coords M y (r • a) = r • T.coords M y a := by
  ext i
  fin_cases i <;> simp [coords]

def rows (a b c d : Event) : Square := Matrix.of ![T.coords M y a,T.coords M y b,
  T.coords M y c,T.coords M y d]

def vol (a b c d : Event) := (T.rows M y a b c d).det

def legs : Fin 4 → Event := ![T.l,T.n,T.u,T.v]

lemma rows_apply (S : Tetrad) (i : Fin 4) :
    T.rows M y S.l S.n S.u S.v i = T.coords M y (S.legs i) := by
  fin_cases i <;> rfl

variable {T M y} {S : Tetrad}

lemma Valid.coordinates (h : T.Valid M y) (a b : Event) :
    (T.coords M y a ᵥ* eta) ⬝ᵥ T.coords M y b = M.g y a b := by
  rw [← h.contract_pair a b]
  simp [Tetrad.contract,coords,dotProduct,eta,Matrix.vecMul,Fin.sum_univ_four]
  ring

lemma Valid.gram (h : T.Valid M y) (k : S.Valid M y) :
    let R := T.rows M y S.l S.n S.u S.v
    R * eta * Rᵀ = eta := by
  dsimp only
  ext i j
  change (T.rows M y S.l S.n S.u S.v i ᵥ* eta) ⬝ᵥ T.rows M y S.l S.n S.u S.v j =
    eta i j
  rw [rows_apply,rows_apply,h.coordinates]
  fin_cases i <;> fin_cases j <;>
    simp [legs,eta,k.ll,k.ln,k.lu,k.lv,k.nl,k.nn,k.nu,k.nv,k.ul,k.un,k.uu,k.uv,k.vl,k.vn,k.vu,k.vv]

theorem Valid.orientation (h : T.Valid M y) (k : S.Valid M y) :
    T.vol M y S.l S.n S.u S.v ^ 2 = 1 := by
  have hd := congrArg Matrix.det (h.gram k)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at hd
  apply mul_right_cancel₀ eta_ne
  rw [vol,one_mul]
  apply Eq.trans _ hd
  ring

end Tetrad

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
