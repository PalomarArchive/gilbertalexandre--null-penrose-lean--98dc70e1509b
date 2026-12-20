module

public import NullPenrose.Restart.PulseProfiles

/-!
# Explicit transverse shear and electric transport in the pulse collar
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

/-!
The remaining trace-free angular Einstein equation and the tangential
Maxwell equation form a coupled linear system on each generator. Writing
its homogeneous part as a scalar times a constant matrix makes the
variation-of-constants solution smooth even at the poles of the sky.
-/

open scoped Matrix.Norms.Operator

def entry (i j : Fin 2) : M2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem entry_apply (i j : Fin 2) (A : M2) : entry i j A = A i j := rfl

def spin (x : ℝ) : M2 := !![0,-1;1-x^2,0]

theorem spin_smooth : ContDiff ℝ ∞ spin := by
  have h : spin = fun x => (!![0,-1;0,0] : M2) +
      (1-x^2) • (!![0,0;1,0] : M2) := by
    ext x i j
    fin_cases i <;> fin_cases j <;> simp [spin]
  rw [h]
  exact contDiff_const.add ((contDiff_const.sub (contDiff_id.pow 2)).smul contDiff_const)

theorem exp_smooth : ContDiff ℝ ∞ (NormedSpace.exp : M2 → M2) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => (NormedSpace.exp_analytic (𝕂:=ℝ) x).contDiffAt

structure System where
  speed : Scalar
  forcing : Params → ℝ → M2
  hs : ContDiff ℝ ∞ speed.uncurry
  hf : ContDiff ℝ ∞ forcing.uncurry

namespace System

variable (L : System)

def phase (p : Params) (y : ℝ) := ∫ t in (0:ℝ)..y, L.speed p t

def forward (p : Params) (y : ℝ) := NormedSpace.exp (L.phase p y • spin p.2)

def backward (p : Params) (y : ℝ) := NormedSpace.exp (-(L.phase p y • spin p.2))

def integrand (p : Params) (y : ℝ) := L.backward p y * L.forcing p y

def solution (p : Params) (y : ℝ) :=
  L.forward p y * ∫ t in (0:ℝ)..y, L.integrand p t

theorem phase_smooth : ContDiff ℝ ∞ L.phase.uncurry := primitive_smooth L.hs 0

theorem forward_smooth : ContDiff ℝ ∞ L.forward.uncurry :=
  exp_smooth.comp (L.phase_smooth.smul (spin_smooth.comp contDiff_fst.snd))

theorem backward_smooth : ContDiff ℝ ∞ L.backward.uncurry :=
  exp_smooth.comp (L.phase_smooth.smul (spin_smooth.comp contDiff_fst.snd)).neg

theorem integrand_smooth : ContDiff ℝ ∞ L.integrand.uncurry :=
  L.backward_smooth.mul L.hf

theorem solution_smooth : ContDiff ℝ ∞ L.solution.uncurry :=
  L.forward_smooth.mul (primitive_smooth L.integrand_smooth 0)

theorem inverse (p : Params) (y : ℝ) : L.forward p y * L.backward p y = 1 := by
  let Z := L.phase p y • spin p.2
  change NormedSpace.exp Z * NormedSpace.exp (-Z) = 1
  erw [← NormedSpace.exp_add_of_commute (Commute.refl Z).neg_right,add_neg_cancel,
    NormedSpace.exp_zero]


theorem initial (p : Params) : L.solution p 0 = 0 := by simp [solution]

theorem forward_diff (p : Params) (y : ℝ) :
    HasDerivAt (L.forward p) (L.speed p y • (spin p.2 * L.forward p y)) y :=
  (hasDerivAt_exp_smul_const' (spin p.2) (L.phase p y)).scomp y
    (primitive_diff L.hs 0 p y)

theorem solution_diff (p : Params) (y : ℝ) :
    HasDerivAt (L.solution p)
      (L.speed p y • (spin p.2 * L.solution p y) + L.forcing p y) y := by
  have h := (L.forward_diff p y).fun_mul (primitive_diff L.integrand_smooth 0 p y)
  apply h.congr_deriv
  rw [smul_mul_assoc,Matrix.mul_assoc]
  change _ + L.forward p y * (L.backward p y * L.forcing p y) = _
  rw [← Matrix.mul_assoc (L.forward p y),L.inverse,Matrix.one_mul]
  rfl

def first (p : Params) (y : ℝ) := L.solution p y 0 0

def second (p : Params) (y : ℝ) := L.solution p y 1 0

theorem first_smooth : ContDiff ℝ ∞ L.first.uncurry :=
  (entry 0 0).contDiff.comp L.solution_smooth

theorem second_smooth : ContDiff ℝ ∞ L.second.uncurry :=
  (entry 1 0).contDiff.comp L.solution_smooth

theorem first_diff (p : Params) (y : ℝ) :
    HasDerivAt (L.first p) (-L.speed p y * L.second p y + L.forcing p y 0 0) y := by
  have h := (entry 0 0).hasFDerivAt.comp_hasDerivAt y (L.solution_diff p y)
  apply h.congr_deriv
  change (L.speed p y • (spin p.2 * L.solution p y) + L.forcing p y) 0 0 = _
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp [spin,second]

theorem second_diff (p : Params) (y : ℝ) :
    HasDerivAt (L.second p)
      (L.speed p y * ((1-p.2^2) * L.first p y) + L.forcing p y 1 0) y := by
  have h := (entry 1 0).hasFDerivAt.comp_hasDerivAt y (L.solution_diff p y)
  apply h.congr_deriv
  change (L.speed p y • (spin p.2 * L.solution p y) + L.forcing p y) 1 0 = _
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp [spin,first]

end System

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
