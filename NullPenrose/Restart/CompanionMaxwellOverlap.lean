module

public import NullPenrose.Restart.CompanionRelativeArea
public import NullPenrose.Restart.CompanionChartDerivative

/-!
# The angular tensor laws for the Maxwell potential and field
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)

namespace Companion


namespace Seed.Matched
variable {C : Bool → Seed} (H : Matched C)
include H


lemma energy : ScalarLaw (fun i => (C i).energy) := by
  intro i j p h
  simp only [Seed.energy,H.radiation.norm_sq h,H.base h]
  rw [mul_div_mul_left _ _ (factor_pos i j p).ne']

lemma raw : ScalarLaw (fun i => (C i).raw) := by
  intro i j p h
  simp only [Seed.raw,profile,H.energy h,H.out h,LongLeg.radial_axes.param]

lemma scale : ScalarLaw (fun i => (C i).scale) := by
  intro i j p h
  exact congrArg _ (H.raw h)

lemma area : Weight (fun i => (C i).area) := by
  intro i j p h
  simp only [Seed.area,H.base h,H.scale h,mul_assoc]

lemma rad : Covector (fun i => (C i).t) (fun i => (C i).z) := by
  intro i j p h
  simp only [t,z,H.scale h,(H.radiation h).1,(H.radiation h).2]
  constructor <;> ring

lemma potential : Covector (fun i => (C i).A) (fun i => (C i).B) := by
  intro i j p h
  have hr := H.rad.integrated (fun i => (C i).t_smooth) (fun i => (C i).z_smooth) h
  simp only [A,B,hr.1,hr.2,(H.angular h).1,(H.angular h).2]
  constructor <;> ring

lemma magnetic : Alternating (fun i => (C i).magnetic) :=
  H.potential.curl (fun i => (C i).smooth_A) (fun i => (C i).smooth_B)

lemma flux : Weight (fun i => (C i).flux₀) := by
  intro i j p h
  simp only [flux₀,H.base h,H.charge h]
  ring

lemma source : Weight (fun i => (C i).electricSource) :=
  H.rad.div (fun i => (C i).t_smooth) (fun i => (C i).z_smooth)

lemma electric : ScalarLaw (fun i => (C i).electric) := by
  intro i j p h
  simp only [Seed.electric,H.flux h,H.source.integrated h,H.area h]
  rw [← mul_add,mul_div_mul_left _ _ (factor_pos i j p).ne']

end Seed.Matched
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
