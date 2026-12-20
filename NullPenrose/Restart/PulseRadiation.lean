module

public import NullPenrose.Restart.PulseComponents

/-!
# The electromagnetic field in a centered spacetime chart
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

namespace Fields

open Component Stereo

variable (F : Fields) (s x d : ℝ)

/-- The electric component and the two horizontal gradients are the
exterior derivative of a potential quadratic in the transverse coordinate. -/
def radiation : Components :=
  let b := profile s x d
  let m := poly (b F.t) (b (dy F.k) + b (dx F.E)) (-(b (dx F.D)))
  skew (poly (b F.E) (constant (-2) * b F.D) (constant 0))
    (m * U x d) (m * V x d) (b F.k * U x d) (b F.k * V x d)

def field (x d : ℝ) : Coord → Mat := ev (F.radiation 0 x d)

theorem field_eq : F.field x d = ev (F.radiation s x d) := by
  funext p
  unfold field radiation
  dsimp only
  rw [ev_skew,ev_skew]
  rfl

theorem radiation_accurate : Accurate (F.radiation s x d) (o s) := by
  have ht := valid_profile s x d F.ht
  have he := valid_profile s x d F.he
  have hD := valid_profile s x d F.D_smooth
  have hu := valid_U s x d
  have hv := valid_V s x d
  have hk := valid_profile s x d F.k_smooth
  have hm := valid_poly ht
    ((valid_profile s x d (dy_smooth F.k_smooth)).add (valid_profile s x d (dx_smooth F.he)))
    (valid_profile s x d (dx_smooth F.D_smooth)).neg
  exact accurate_skew
    (valid_poly he ((valid_const _ (-2)).mul hD) (valid_const _ 0))
    (hm.mul hu) (hm.mul hv) (hk.mul hu) (hk.mul hv)

theorem field_smooth : matrixSmooth (F.field x d) := (F.radiation_accurate 0 x d).smooth

theorem field_value :
    F.field x d (o s) = (F.coefficients (0,x) s d).F := by
  rw [F.field_eq s,(F.radiation_accurate s x d).val]
  simp [radiation,profile,y,Coefficients.F,coefficients]

theorem field_first :
    pdM (F.field x d) (o s) = (F.coefficients (0,x) s d).dF := by
  rw [F.field_eq s,(F.radiation_accurate s x d).d]
  funext i
  fin_cases i <;>
    simp [radiation,profile,y,Coefficients.dF,coefficients,Component.unit] <;>
    congr 1 <;> ring

end Fields

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
