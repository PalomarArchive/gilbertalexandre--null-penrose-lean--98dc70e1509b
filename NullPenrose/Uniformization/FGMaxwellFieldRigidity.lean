module

public import NullPenrose.Uniformization.FGMaxwellEnergyRigidity

/-!
# Equality in the two Maxwell flux estimates

For an optically spherical series, integrating the charge pairing gives equality
in the Cauchy bound at every direction. Both electric and magnetic flux densities
are thereby determined, with the square of the sky Jacobian as their weight.
This step also covers zero total charge.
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

open NullPenrose.ChargedPenrose Coulomb Polar

namespace Spherical

variable {Y : ℕ → Physical} {a ν Q : ℝ} {C : Clock Y} {G : Gauge C}
    (h : Spherical G a Q)
include h

lemma pressure_zero (n : ℕ) (x : Sph) : (Y n).p (pt x) = 0 := by
  rw [G.pressure,h.pressure,mul_zero]

lemma finite_matter (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (Y n) x)) :
    matter (Y n) x s = (C.jac n x)^4 * Q^2 / (s + intercept (Y n) x)^4 := by
  have hc := C.positive n x
  rw [G.matter_eq h.affine n x hs,h.energy _ _ (div_nonneg hs.1 hc.le),
    h.affine.intercept_affine,div_add' _ _ _ hc.ne',mul_comm a (C.jac n x),div_pow,
    div_div_eq_mul_div,mul_comm]

lemma initial_connection (n : ℕ) (x : Sph) :
    connection (Y n) x 0 = -(C.jac n x)⁻¹ • tgrad (G.measureScale n) (pt x) := by
  obtain ⟨w,hw⟩ := represents x
  apply ShearedFit.tangent_ext (axes_frame w)
  · rw [show nVec w.1 w.2 = _ from hw]
    exact tproj_tangent (pt_dot_self _) _
  · rw [show nVec w.1 w.2 = _ from hw,smul_dotProduct,tgrad_tan _ _ (pt_dot_self _),smul_zero]
  ext i
  have ht : axes w i ⬝ᵥ pt x = 0 := by rw [← hw]; exact Screen.tangent (axes_frame w) i
  change connection (Y n) x 0 ⬝ᵥ axes w i = _ ⬝ᵥ _
  rw [G.torsion _ _ _ ht,h.torsion,zero_dotProduct,zero_add,G.shift_eq h.affine]

lemma weighted_initial (n : ℕ) (x : Sph) :
    intercept (Y n) x • connection (Y n) x 0 = -tgrad (Y n).u (pt x) := by
  rw [h.initial_connection,G.delay_gradient h.affine,h.affine.intercept_affine,
    smul_smul,mul_neg,mul_right_comm,mul_inv_cancel₀ (C.positive n x).ne',one_mul,neg_smul]

lemma weighted_connection (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (Y n) x)) :
    (s + intercept (Y n) x) • connection (Y n) x s = -tgrad (Y n).u (pt x) := by
  have hr := add_pos_of_nonneg_of_pos hs.1 (Rest.intercept_pos (Y n) x)
  apply smul_right_injective _ hr.ne'
  dsimp only
  rw [smul_smul,← sq,MomentumLaw.connection_law (h.affine.saturated n) x hs,
    sq,mul_smul,h.weighted_initial,add_smul,smul_neg,smul_neg]
  abel

theorem finite_connection (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (Y n) x)) :
    connection (Y n) x s = -(s + intercept (Y n) x)⁻¹ • tgrad (Y n).u (pt x) := by
  have hr := add_pos_of_nonneg_of_pos hs.1 (Rest.intercept_pos (Y n) x)
  rw [neg_smul,← smul_neg,← h.weighted_connection n x hs,inv_smul_smul₀ hr.ne']


variable (L : Series Y a ν Q)

lemma total_bound (n : ℕ) (x : Sph) :
    total (Y n) (L.field n) x ≤ (C.jac n x)^4 * Q^2 := by
  have hs : (0:ℝ) ∈ Icc 0 (time (Y n) x) := ⟨le_rfl,(time_pos _ _).le⟩
  have hb := matter_bound (h.affine.saturated n) (L.equations n) x hs
  rw [h.finite_matter n x hs,zero_add] at hb
  exact (div_le_div_iff_of_pos_right (pow_pos (Rest.intercept_pos _ _) 4)).mp hb

lemma paired_le (n : ℕ) (x : Sph) :
    paired (Y n) (L.field n) x ≤ (C.jac n x)^2 * Q^2 := by
  have hb := @paired_bound (Y n) (L.field n) x
  rw [L.charge] at hb
  apply hb.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow Q,Real.sq_sqrt (total_nonnegative _)]
  apply (mul_le_mul_of_nonneg_left (h.total_bound L n x) (sq_nonneg Q)).trans_eq
  ring

lemma paired_exact (ha : 0 < a) (n : ℕ) (x : Sph) :
    paired (Y n) (L.field n) x = (C.jac n x)^2 * Q^2 := by
  let _ := round_sky_full_support
  have hc : Continuous (fun y => (C.jac n y)^2 * Q^2) :=
    by
      simp_rw [← G.measure_eq n]
      exact (((G.measure_C1 n).continuous.comp continuous_pt).pow _).mul continuous_const
  let f := fun y => (C.jac n y)^2 * Q^2 - paired (Y n) (L.field n) y
  have hf : Continuous f := hc.sub paired_cont
  have hi : (∫ y, f y ∂skyMeasure) = 0 := by
    have hu := integral_initial_sq (Y n)
    simp_rw [L.area, h.affine.initial_affine, mul_pow] at hu
    rw [integral_mul_const] at hu
    have hj : (∫ y, (C.jac n y)^2 ∂skyMeasure) = 1 :=
      mul_right_cancel₀ (sq_pos_of_pos ha).ne' (hu.trans (one_mul _).symm)
    unfold f
    rw [integral_sub (compact_integrable hc) (compact_integrable paired_cont),
      integral_mul_const,integral_paired,L.charge,hj,one_mul,sub_self]
  have hv := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ f from fun y => sub_nonneg.mpr (h.paired_le L n y))
      (compact_integrable hf)).mp hi
  exact (sub_eq_zero.mp (congrFun (Measure.eq_of_ae_eq hv hf continuous_const) x)).symm

lemma field_exact (ha : 0 < a) (n : ℕ) (x : Sph) :
    first (Y n) (L.field n) x = (C.jac n x)^2 * (L.field n).Q (Y n) ∧
    second (Y n) (L.field n) x = (C.jac n x)^2 * (L.field n).magneticCharge (Y n) := by
  have hp := h.paired_exact L ha n x
  have hQ := @norm_identity (Y n) (L.field n)
  rw [L.charge] at hQ
  let f := first (Y n) (L.field n) x - (C.jac n x)^2 * (L.field n).Q (Y n)
  let g := second (Y n) (L.field n) x - (C.jac n x)^2 * (L.field n).magneticCharge (Y n)
  have he : f^2 + g^2 ≤ 0 := by
    calc f^2 + g^2 = total (Y n) (L.field n) x -
        2 * (C.jac n x)^2 * paired (Y n) (L.field n) x + (C.jac n x)^4 * Q^2 := by
          rw [hQ]
          unfold f g total paired
          ring
      _ ≤ 0 := by rw [hp]; linarith [h.total_bound L n x]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (show f^2 = 0 by
    linarith [sq_nonneg f,sq_nonneg g])),sub_eq_zero.mp
    (sq_eq_zero_iff.mp (show g^2 = 0 by linarith [sq_nonneg f,sq_nonneg g]))⟩

theorem coulomb_field (ha : 0 < a) (n : ℕ) (x : Sph)
    {s : ℝ} (hs : s ∈ Icc 0 (time (Y n) x)) :
    let F := L.field n
    F.t (s,pt x) = 0 ∧
      F.p (s,pt x) = (C.jac n x)^2 * F.Q (Y n) / (s + intercept (Y n) x)^2 ∧
      F.b (s,pt x) = (C.jac n x)^2 * F.magneticCharge (Y n) / (s + intercept (Y n) x)^2 := by
  obtain ⟨hp,hb⟩ := h.field_exact L ha n x
  simpa only [hp,hb] using components (h.affine.saturated n) (L.equations n) x hs

lemma total_exact (ha : 0 < a) (n : ℕ) (x : Sph) :
    total (Y n) (L.field n) x = (C.jac n x)^4 * Q^2 := by
  obtain ⟨hp,hb⟩ := h.field_exact L ha n x
  have hQ := @norm_identity (Y n) (L.field n)
  rw [L.charge] at hQ
  rw [total,hp,hb,hQ]
  ring

end Spherical
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
