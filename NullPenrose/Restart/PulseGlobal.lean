module

public import NullPenrose.Restart.PulseDifferential

/-!
# A single global metric and electromagnetic potential on the collar
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Fit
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

open Component Stereo

namespace Fields

variable (F : Fields)

def eval (f : Scalar) (z : Ambient) := f (0,z.2.2 2) z.1

/-- The global metric is restricted to vectors tangent to the sphere in its
last argument. Its angular trace-free perturbation is twice h (dX²)ᵒ. -/
def globalMetric (z a b : Ambient) : ℝ :=
  let t := z.2.1
  let X := z.2.2 2
  let h := a.2.2 ⬝ᵥ b.2.2
  let c := eval;
  -(a.1 * b.2.1 + a.2.1 * b.1) +
    t^2 * c F.A z * a.1 * b.1 +
    t * (2 * c F.w z + t * c F.B z) * (a.1 * b.2.2 2 + a.2.2 2 * b.1) +
    c F.area z * (1 + t * (c F.p z + t * c F.C z)) * h +
    t * c F.h z * (2 * a.2.2 2 * b.2.2 2 - (1-X^2) * h)

def globalPotential (z a : Ambient) : ℝ :=
  z.2.1 * (-eval F.E z + z.2.1 * eval F.D z) * a.1 +
    (eval F.α z + z.2.1 * eval F.k z) * a.2.2 2

def globalField (z a b : Ambient) : ℝ :=
  let t := z.2.1
  (eval F.E z - 2*t*eval F.D z) * (a.1*b.2.1 - a.2.1*b.1) +
    (eval F.t z + t*(eval (dy F.k) z+eval (dx F.E) z-t*eval (dx F.D) z)) *
      (a.1*b.2.2 2 - a.2.2 2*b.1) +
    eval F.k z * (a.2.1*b.2.2 2 - a.2.2 2*b.2.1)

theorem eval_smooth {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (eval f) :=
  hf.comp (show ContDiff ℝ ∞ (fun z : Ambient => (((0:ℝ),z.2.2 2),z.1)) by fun_prop)


theorem metric_smooth :
    ContDiff ℝ ∞ (fun p : Ambient × Ambient × Ambient =>
      F.globalMetric p.1 p.2.1 p.2.2) := by
  have hA := eval_smooth F.A_smooth
  have hB := eval_smooth F.B_smooth
  have hC := eval_smooth F.C_smooth
  have ha := eval_smooth F.area_smooth
  have hw := eval_smooth F.hw
  have hp := eval_smooth F.hp
  have hh := eval_smooth F.h_smooth
  simp only [globalMetric,dot3]
  fun_prop

theorem globalPotential_smooth : ContDiff ℝ ∞ F.globalPotential.uncurry := by
  have hD := eval_smooth F.D_smooth
  have hE := eval_smooth F.he
  have hα := eval_smooth F.hα
  have hk := eval_smooth F.k_smooth
  change ContDiff ℝ ∞ (fun p : Ambient × Ambient => F.globalPotential p.1 p.2)
  unfold globalPotential
  fun_prop

theorem globalField_smooth :
    ContDiff ℝ ∞ (fun p : Ambient × Ambient × Ambient =>
      F.globalField p.1 p.2.1 p.2.2) := by
  have hD := eval_smooth F.D_smooth
  have hE := eval_smooth F.he
  have ht := eval_smooth F.ht
  have hk := eval_smooth F.k_smooth
  have hD' := eval_smooth (dx_smooth F.D_smooth)
  have hE' := eval_smooth (dx_smooth F.he)
  have hk' := eval_smooth (dy_smooth F.k_smooth)
  simp only [globalField]
  fun_prop

variable (θ φ : ℝ)

theorem potential_pull :
    pullPotential θ φ F.globalPotential = F.potential (cos θ) (-sin θ) := by
  funext p i
  fin_cases i <;>
    simp [pullPotential,globalPotential,potential,electricPotential,angularPotential,
      basis_eq,dir_height,embed,sphere_height,Component.unit,eval,along]

theorem field_pull :
    pullMetric θ φ F.globalField = F.field (cos θ) (-sin θ) := by
  funext p
  rw [F.field_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pullMetric,globalField,Coefficients.form,basis_eq,dir_height,embed,
      sphere_height,Component.unit,eval,along] <;> first | ring1 | (left; left; ring)


theorem chart_explicit (x d : ℝ) (p : Coord) :
    F.chart x d p =
      let m := along x d F.area p * (T.f p*T.f p)
      let a := along x d F.h p * ((U x d).f p*(U x d).f p - (V x d).f p*(V x d).f p)
      let l := 2 * along x d F.w p
      slots (0 + p 1 * (0 + p 1 * along x d F.A p))
        (0 + p 1 * (l * (U x d).f p + p 1 * (along x d F.B p * (U x d).f p)))
        (0 + p 1 * (l * (V x d).f p + p 1 * (along x d F.B p * (V x d).f p)))
        (m + p 1 * (m * along x d F.p p + a + p 1 * (along x d F.C p * m)))
        (0 + p 1 * (2 * along x d F.h p * (U x d).f p * (V x d).f p + p 1 * 0))
        (m + p 1 * (m * along x d F.p p - a + p 1 * (along x d F.C p * m))) := by
  unfold chart components
  dsimp only
  rw [ev_covariant]
  rfl

set_option maxHeartbeats 1800000 in
theorem metric_pull :
    pullMetric θ φ F.globalMetric = F.chart (cos θ) (-sin θ) := by
  funext p
  have hd : (-sin θ)^2 = 1 - cos θ ^ 2 := by nlinarith [sin_sq_add_cos_sq θ]
  have hg := grad_sq (cos θ) (-sin θ) hd p
  rw [F.chart_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pullMetric,globalMetric,slots,basis_eq,dir_height,round_metric,axis,embed,
      sphere_height,Component.unit,eval,along] <;>
    first | ring1 | linear_combination p 1 * F.h (0,(X (cos θ) (-sin θ)).f p) (p 0) * hg

end Fields

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
