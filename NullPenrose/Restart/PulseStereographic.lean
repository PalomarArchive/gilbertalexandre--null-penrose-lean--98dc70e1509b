module

public import NullPenrose.Restart.PulseComposition

/-!
# Stereographic normal coordinates at an arbitrary generator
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

namespace Stereo

open Component

/-- The chart center at affine time s on the characteristic sheet. -/
def o (s : ℝ) : Coord := ![s,0,0,0]

def y (s : ℝ) := coordinate 0 s
def n := coordinate 1 0
def u := coordinate 2 0
def v := coordinate 3 0

def denom := constant 1 + (u*u+v*v) * constant (1/4)
def T := denom⁻¹
def γ := T*T

/-- Zonal height and its angular derivatives. No polar denominator is used. -/
def X (x d : ℝ) := constant x * (constant 2*T-constant 1) + constant d * T * u
def U (x d : ℝ) := T * (constant d - (X x d + constant x)*u*constant (1/2))
def V (x d : ℝ) := -(T * (X x d + constant x) * v * constant (1/2))

theorem denom_pos (p : Coord) : 0 < denom.f p := by
  change 0 < 1 + (p 2*p 2+p 3*p 3)*(1/4)
  nlinarith [sq_nonneg (p 2),sq_nonneg (p 3)]

theorem valid_y (s : ℝ) : (y s).Valid (o s) := valid_coordinate _ _ rfl
theorem valid_n (s : ℝ) : n.Valid (o s) := valid_coordinate _ _ rfl
theorem valid_u (s : ℝ) : u.Valid (o s) := valid_coordinate _ _ rfl
theorem valid_v (s : ℝ) : v.Valid (o s) := valid_coordinate _ _ rfl

theorem valid_T (s : ℝ) : T.Valid (o s) := by
  have h := ((valid_u s).mul (valid_u s)).add ((valid_v s).mul (valid_v s))
  exact ((valid_const _ 1).add (h.mul (valid_const _ (1/4)))).inv
    (fun p => (denom_pos p).ne')

theorem valid_γ (s : ℝ) : γ.Valid (o s) := (valid_T s).mul (valid_T s)

theorem valid_X (s x d : ℝ) : (X x d).Valid (o s) :=
  ((valid_const _ x).mul (((valid_const _ 2).mul (valid_T s)).sub
    (valid_const _ 1))).add (((valid_const _ d).mul (valid_T s)).mul (valid_u s))

theorem valid_U (s x d : ℝ) : (U x d).Valid (o s) :=
  (valid_T s).mul ((valid_const _ d).sub
    ((((valid_X s x d).add (valid_const _ x)).mul (valid_u s)).mul (valid_const _ _)))

theorem valid_V (s x d : ℝ) : (V x d).Valid (o s) :=
  ((((valid_T s).mul ((valid_X s x d).add (valid_const _ x))).mul
    (valid_v s)).mul (valid_const _ _)).neg


/-- Projector onto the two centered angular axes. -/
def axis (i j : Index) := unit 2 i * unit 2 j + unit 3 i * unit 3 j

@[simp] theorem T_v : T.v = 1 := by norm_num [T,denom,u,v]
@[simp] theorem T_d (i : Index) : T.d i = 0 := by norm_num [T,denom,u,v]
@[simp] theorem T_dd (i j : Index) : T.dd i j = -axis i j / 2 := by
  norm_num [T,denom,u,v,axis]
  ring

@[simp] theorem γ_v : γ.v = 1 := by simp [γ]
@[simp] theorem γ_d (i : Index) : γ.d i = 0 := by simp [γ]
@[simp] theorem γ_dd (i j : Index) : γ.dd i j = -axis i j := by
  simp [γ]

@[simp] theorem X_v (x d : ℝ) : (X x d).v = x := by norm_num [X,u]
@[simp] theorem X_d (x d : ℝ) (i : Index) : (X x d).d i = d * unit 2 i := by
  simp [X,u]
@[simp] theorem X_dd (x d : ℝ) (i j : Index) : (X x d).dd i j = -x * axis i j := by
  norm_num [X,u]
  ring
@[simp] theorem U_v (x d : ℝ) : (U x d).v = d := by simp [U,u]
@[simp] theorem U_d (x d : ℝ) (i : Index) : (U x d).d i = -x * unit 2 i := by
  simp [U,u]
  ring
@[simp] theorem V_v (x d : ℝ) : (V x d).v = 0 := by simp [V,v]
@[simp] theorem V_d (x d : ℝ) (i : Index) : (V x d).d i = -x * unit 3 i := by
  simp [V,v]
  ring


theorem T_pos (p : Coord) : 0 < T.f p := inv_pos.mpr (denom_pos p)

theorem T_mul (p : Coord) :
    T.f p * (1 + (p 2 * p 2 + p 3 * p 3) * (1/4)) = 1 :=
  inv_mul_cancel₀ (denom_pos p).ne'

theorem pd_T (i : Index) (p : Coord) :
    pd i T.f p = -T.f p ^ 2 * (p 2 * unit 2 i + p 3 * unit 3 i) / 2 := by
  have hd (j : Index) := hasDerivAt_pi.mp (hasDerivAt_update p i (p i)) j
  have hh := (((hd 2).fun_mul (hd 2)).fun_add
    ((hd 3).fun_mul (hd 3))).mul_const ((1:ℝ)/4)
  have hn : (1:ℝ) + ((update p i (p i) 2 * update p i (p i) 2 +
      update p i (p i) 3 * update p i (p i) 3) * (1/4)) ≠ 0 := by
    rw [update_eq_self]
    exact (denom_pos p).ne'
  have hi := ((hh.const_add 1).inv hn).deriv
  change pd i T.f p = _ at hi
  rw [hi]
  simp only [Pi.single_apply,Component.unit,update_eq_self]
  change _ = -(1+(p 2*p 2+p 3*p 3)*(1/4))⁻¹ ^ 2 * _ / _
  rw [inv_pow]
  ring

theorem pd_X (x d : ℝ) (i : Index) (p : Coord) :
    pd i (X x d).f p = (U x d).f p * unit 2 i + (V x d).f p * unit 3 i := by
  have hd := pd_spec (valid_T 0).smooth p i
  have hu := hasDerivAt_pi.mp (hasDerivAt_update p i (p i)) 2
  have he := ((((hd.const_mul 2).sub_const 1).const_mul x).fun_add
    ((hd.const_mul d).fun_mul hu)).deriv
  change pd i (X x d).f p = _ at he
  rw [he,pd_T]
  simp only [Pi.single_apply,Component.unit,update_eq_self]
  change _ = T.f p * (d - ((x*(2*T.f p-1)+d*T.f p*p 2)+x)*p 2*(1/2)) * _ +
    -(T.f p * ((x*(2*T.f p-1)+d*T.f p*p 2)+x) * p 3 * (1/2)) * _
  ring

@[simp] theorem pd_two (x d : ℝ) : pd 2 (X x d).f = (U x d).f := by
  funext p
  simp [pd_X,Component.unit]

@[simp] theorem pd_three (x d : ℝ) : pd 3 (X x d).f = (V x d).f := by
  funext p
  simp [pd_X,Component.unit]


theorem pd_UV (x d : ℝ) (p : Coord) :
    pd 2 (V x d).f p = pd 3 (U x d).f p := by
  rw [← pd_three,← pd_two]
  exact pd_mixed (valid_X 0 x d).smooth _ _ _

theorem pd_radial (x d : ℝ) (i : Index) (hi : i = 0 ∨ i = 1) (p : Coord) :
    pd i (X x d).f p = 0 ∧ pd i (U x d).f p = 0 ∧ pd i (V x d).f p = 0 := by
  have hx : pd i (X x d).f = fun _ => 0 := by
    funext z
    rcases hi with rfl|rfl <;> simp [pd_X,Component.unit]
  rw [← pd_two,← pd_three,pd_mixed (valid_X 0 x d).smooth i 2,
    pd_mixed (valid_X 0 x d).smooth i 3,hx]
  simp [pd]

def profile (s x d : ℝ) (f : Scalar) := lift f (X x d) (y s)

theorem valid_profile (s x d : ℝ) {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry) :
    (profile s x d f).Valid (o s) := (valid_X s x d).lifted (valid_y s) hf

end Stereo

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
