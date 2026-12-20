module

public import NullPenrose.Uniformization.SachsCylinderEnd
public import NullPenrose.Characteristic.QuasilinearSecant

/-!
# Smooth eigenvalue profiles for the divergent-aspect example

Use the exponential of the trace-free Hessian of the zonal harmonic
x₃² − 1/3. A divided difference keeps both poles regular. The scalar s
is the squared length of the projected polar axis.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Divergent

open scoped ContDiff
open Sobolev.ContinuousGradient (coordinate_dot)

open NullPenrose.Characteristic.Quasilinear

def factor (a s : ℝ) := secantMap Real.exp (-a*s,a*s) (2*a)

lemma factor_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => factor z.1 z.2) :=
  ((secantMap_smooth Real.contDiff_exp).comp
    ((contDiff_fst.neg.mul contDiff_snd).prodMk (contDiff_fst.mul contDiff_snd))).clm_apply
    (contDiff_const.mul contDiff_fst)

lemma factor_zero (s : ℝ) : factor 0 s = 0 := by simp [factor]

lemma factor_identity (a s : ℝ) :
    factor a s * s = Real.exp (a*s) - Real.exp (-a*s) := by
  rw [factor,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,
    show s * (2*a) = a*s - -a*s by ring]
  exact secantMap_apply Real.contDiff_exp _ _

lemma factor_pole (a : ℝ) : factor a 0 = 2*a := by
  have hd : HasDerivAt (fun s => factor a s * s) (factor a 0) 0 := by
    have h := ((factor_smooth.comp
      ((contDiff_const (c := a)).prodMk contDiff_id)).differentiable (by simp) 0).hasDerivAt
    exact (h.mul (hasDerivAt_id' 0)).congr_deriv (by simp)
  simp_rw [factor_identity] at hd
  have hp := ((hasDerivAt_id' (0:ℝ)).const_mul a).exp.sub
    ((hasDerivAt_id' (0:ℝ)).const_mul (-a)).exp
  exact hd.unique (hp.congr_deriv (by simp;ring))

lemma factor_derivative (a s : ℝ) :
    HasDerivAt (fun t => factor t s) (Real.exp (a*s) + Real.exp (-a*s)) a := by
  by_cases hs : s = 0
  · subst s
    simp only [factor_pole,mul_zero,Real.exp_zero]
    simpa [one_add_one_eq_two] using (hasDerivAt_id' a).const_mul 2
  have h := ((hasDerivAt_id' a).mul_const s).exp.sub (((hasDerivAt_id' a).neg).mul_const s).exp
  refine ((h.div_const s).congr_of_eventuallyEq
    (Eventually.of_forall (fun t => (eq_div_iff hs).mpr (factor_identity t s)))).congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
