module

public import NullPenrose.Characteristic.ShearShift

/-!
# Orthonormal lift of a change of observer

The differential of the sky map is conformal. Multiplying by its
redshift sends orthonormal angular frames to orthonormal angular frames.
We extend this action in the normal direction by sending the source
unit normal to the target unit normal.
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

open Boost

namespace Lift

def correction (v : V3) (t : ℝ) (x : V3) : V3 :=
  (1 - cosh t) • act v t x + sinh t • v

def U (v : V3) (t : ℝ) (x : V3) : Endo :=
  ContinuousLinearMap.id ℝ V3 +
    (axial v).smulRight ((cosh t - 1) • v - sinh t • act v t x) +
    (axial x).smulRight (correction v t x)

lemma apply (v : V3) (t : ℝ) (x a : V3) :
    U v t x a = a + (v ⬝ᵥ a) • ((cosh t - 1) • v - sinh t • act v t x) +
      (x ⬝ᵥ a) • correction v t x := rfl

lemma correction_C2 (v : V3) (t : ℝ) : ContDiff ℝ 2 (correction v t) := by
  unfold correction
  have ha := act_C2 v t
  fun_prop

lemma U_C2 (v : V3) (t : ℝ) : ContDiff ℝ 2 (U v t) := by
  apply contDiff_clm_apply_iff.mpr
  intro a
  simp only [apply]
  have ha := act_C2 v t
  have hc := correction_C2 v t
  have hd : ContDiff ℝ 2 (fun x : V3 => x ⬝ᵥ a) := contDiff_dot contDiff_id contDiff_const
  fun_prop

lemma U_cont (v x a : V3) : Continuous fun t => U v t x a := by
  have hp : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
  have ha := (act_joint v).continuous.comp hp
  change Continuous (fun t => act v t x) at ha
  simp only [apply, correction]
  fun_prop

variable {v x : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) (hx : x ⬝ᵥ x = 1)
include hv hx

lemma normal : U v t x x = act v t x := by
  rw [apply, hx, one_smul, correction]
  have h := fac_act v t x
  rw [Boost.num, fac_eq hv t hx, raw] at h
  linear_combination (norm := module) -h

lemma tangential {a : V3} (ha : a ⬝ᵥ x = 0) :
    U v t x a = fac v t x • fderiv ℝ (act v t) x a := by
  have h := d_num_decomp hv t hx a
  rw [d_num] at h
  rw [apply, dotProduct_comm x a, ha, zero_smul, add_zero]
  linear_combination (norm := module) h

lemma tangent {a : V3} (ha : a ⬝ᵥ x = 0) : U v t x a ⬝ᵥ act v t x = 0 := by
  rw [tangential hv t hx ha, smul_dotProduct, d_act_tan hv t hx ha, smul_zero]

lemma isometry {a b : V3} (ha : a ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0) :
    U v t x a ⬝ᵥ U v t x b = a ⬝ᵥ b := by
  rw [tangential hv t hx ha, tangential hv t hx hb, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, conformal hv t hx ha hb]

lemma orthogonal (a b : V3) : U v t x a ⬝ᵥ U v t x b = a ⬝ᵥ b := by
  have h (p : V3) : U v t x p = U v t x (tproj x p) +
      (p ⬝ᵥ x) • act v t x := by
    rw [tproj, map_sub, map_smul, normal hv t hx, sub_add_cancel]
  rw [h a, h b, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_comm (act _ _ _) (U _ _ _ _),
    isometry hv t hx (tproj_tangent hx _) (tproj_tangent hx _),
    tangent hv t hx (tproj_tangent hx _), tangent hv t hx (tproj_tangent hx _),
    act_unit hv t hx, tproj_dot_tan (tproj_tangent hx _)]
  simp only [tproj, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

lemma dual_apply (a : V3) : dual (U v t x) (U v t x a) = a := by
  ext i
  rw [Tensor.dual_apply, Screen.trans, orthogonal hv t hx]
  simp

omit hv hx in
lemma zero (a : V3) : U v 0 x a = a := by
  simp [apply, correction]

end Lift

end

end NullPenrose.ShearedFit
