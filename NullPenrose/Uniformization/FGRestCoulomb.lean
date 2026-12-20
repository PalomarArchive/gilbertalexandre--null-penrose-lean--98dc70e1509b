module

public import NullPenrose.Uniformization.FGRestSlices

/-!
# Coulomb rigidity on the original finite segments

For an arbitrary positive terminal graph the actual Gaussian chart
induces a rest-sky restriction of the same sheet. Its normalized
duration is the original generator time times the rest-sky area slope.
The full constrained fields follow on the entire segment, and the
orientation fixes the sign of the magnetic flux.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace BoundaryMaxwell

open EM NullPenrose.ChargedPenrose AffineChart

namespace Slices

variable {S : Source} {O V : Observer} {a Q ν : ℝ} {W U : TwoForm}
    (m : Matter S W U ν) (h : RNGeometry (reframe (S.sheet ν) O V) a Q)
    (ha : 0 < a)


/-- Coordinates on a finite cylinder obtained by cutting the original
affine chart at K and using the limiting rest labels. -/
structure Level (m : Matter S W U ν) (O V : Observer) (K : Source.Cut) where
  expands : FinallyExpanding S.M K.T
  Y : Affine.Sky (Source.segment m.full K expands).geometry
  labels : Y.φ = (skyChange O V).F

def level (K : Source.Cut) : Level m O V K :=
  ⟨expanding h ha K,sky m h ha K,rfl⟩

variable {m} {K : Source.Cut} (D : Level m O V K)

lemma valid : D.Y.normalized.Admissible ν :=
  (Source.segment m.full K D.expands).admissible (m.residual K D.expands).energy D.Y

def physical : Physical :=
  let Y := D.Y
  let H := valid D
  Y.normalized.S.induced Y.normalized.M.torsion (stress H) (GaussianEnd.pressure H)
    (Trace.torsion_C1 Y) (stress_cont H) (pressure_cont H) (dominant H) (pressure_initial H)


def attachment : (S.sheet ν).Restriction (physical D) (skyChange O V) := by
  let Y := D.Y
  let H := valid D
  let M := Source.identification (S := S) (I := Y.input) (F := skyChange O V)
    (ν := ν) rfl (fun x => (congrFun D.labels (pt x)).trans ((skyChange O V).f_eq x)) H
  exact M.induced (Trace.torsion_C1 Y) (stress_cont H) (pressure_cont H)
    (dominant H) (pressure_initial H) (fun _ => rfl)

def rest : (reframe (S.sheet ν) O V).Restriction (physical D) Diffeo.identity :=
  (attachment D).pullback (fun _ => rfl) (skyChange_oriented O V)

lemma area : (physical D).aC = (S.sheet ν).horizon :=
  (attachment D).horizon_eq (skyChange_oriented O V)

include D in
lemma area_rest : (reframe (S.sheet ν) O V).horizon = (S.sheet ν).horizon :=
  ((rest D).horizon_eq RoundLevel.identity_oriented).symm.trans (area D)

lemma equations : (D.Y.field W).Equations (physical D) := by
  let Y := D.Y
  let H := valid D
  have hs := paired_input Y.input (m.free K).paired
  have hm := remaining_input Y.input (m.residual K D.expands).remaining
  exact Y.normalized.S.induced_equations Y.normalized.M.torsion (stress H)
    (GaussianEnd.pressure H) (Trace.torsion_C1 Y) (stress_cont H) (pressure_cont H)
    (dominant H) (pressure_initial H) (Y.field W) hs.closedFields
      (hm.remaining H.dominant.convergence)

lemma charge : (D.Y.field W).totalCharge (physical D) =
    initialCharge S.M W := by
  let Y := D.Y
  let H := valid D
  exact (Y.normalized.S.induced_charge Y.normalized.M.torsion (stress H)
    (GaussianEnd.pressure H) (Trace.torsion_C1 Y) (stress_cont H) (pressure_cont H)
    (dominant H) (pressure_initial H) (Y.field W)).trans (Y.charge_eq W)


lemma duration (x : Sph) :
    D.Y.normalized.S.T (pt x) = K.T (pt ((skyChange O V).φ x)) * (rest D).scale (pt x) := by
  let I := D.Y.input
  have ht := last_time (S.input_affine (I := I) rfl) (pt_dot_self x)
  have hp : 0 < speed I (pt x) := speed_pos I x
  rw [← (skyChange O V).f_eq,← D.labels]
  change _ = I.endTime (I.φ (pt x)) * (speed I (pt x))⁻¹
  rw [ht,mul_inv_cancel_right₀ hp.ne']
  rfl

include h ha in
lemma dilation_eq (x : Sph) :
    dilation D.Y.input (pt x) = slope S O V ν x :=
  RoundLevel.scale (rest D) h ha x

include h ha in
theorem coulomb (he : (S.sheet ν).horizon = a) (hQ : initialCharge S.M W = Q) :
    D.Y.normalized.Coulomb (W.pull D.Y.input.map) ν := by
  let Y := D.Y
  let H := valid D
  have hf := RoundLevel.dyonic (rest D) h ha (equations D)
    ((charge D).trans hQ) ((area_rest D).trans he)
  have hr := (EM.center_iff _ _).mp hf
  apply (Y.normalized.coulomb_iff _ ν H.dominant.convergence).mpr
  exact Y.normalized.S.fields_of_RN Y.normalized.M.torsion (stress H)
    (GaussianEnd.pressure H) (Trace.torsion_C1 Y) (stress_cont H) (pressure_cont H)
    (dominant H) (pressure_initial H) (cross H) (Y.field W) EM.center hr


lemma signed (w : ℝ × ℝ) :
    D.Y.signed w = D.Y.jac (skyPt w) := by
  let Y := D.Y
  have ht : Y.signed w = (skyChange O V).jacobian (pt (skyPt w)) := by
    rw [Diffeo.jacobian_apply _ _ (axes_frame w),oriented_triple,dotProduct_comm]
    simp only [Affine.Sky.signed,Affine.Sky.pushed,Affine.Sky.angular,Y,D.labels]
    rfl
  exact (sq_eq_sq₀ (ht.symm ▸ (skyChange_oriented O V (skyPt w)).le)
    (Y.jac_pos w).le).mp (Y.signed_sq w)

lemma magnetic :
    D.Y.normalized.S.fluxMean (D.Y.field W).b = magneticFlux W := by
  let Y := D.Y
  have hc : Continuous (fun x : Sph => W.density (0,pt x)) :=
    W.density_C2.continuous.comp (continuous_const.prodMk continuous_pt)
  rw [Y.mean_zero,magneticFlux,Y.initial_integral hc]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  dsimp only
  rw [Y.magnetic_zero W w,signed D]

lemma sky_area : D.Y.normalized.S.aC = (S.sheet ν).horizon := by
  let Y := D.Y
  let H := valid D
  exact (Y.normalized.S.induced_area Y.normalized.M.torsion (stress H)
    (GaussianEnd.pressure H) (Trace.torsion_C1 Y) (stress_cont H) (pressure_cont H)
    (dominant H) (pressure_initial H)).symm.trans (area D)

lemma sky_charge : D.Y.normalized.S.charge
    ((W.pull D.Y.input.map).field D.Y.normalized.S) =
      initialCharge S.M W := D.Y.charge_eq W

lemma dyonic (H : D.Y.normalized.Coulomb (W.pull D.Y.input.map) ν) :
    (D.Y.field W).Dyonic (physical D) := by
  let Y := D.Y
  let H' := valid D
  have hf := (Y.normalized.coulomb_iff _ ν H'.dominant.convergence).mp H
  apply (EM.center_iff _ _).mpr
  exact Y.normalized.S.RN_of_fields Y.normalized.M.torsion (stress H')
    (GaussianEnd.pressure H') (Trace.torsion_C1 Y) (stress_cont H') (pressure_cont H')
    (dominant H') (pressure_initial H') (Y.field W) EM.center hf

end Slices
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
