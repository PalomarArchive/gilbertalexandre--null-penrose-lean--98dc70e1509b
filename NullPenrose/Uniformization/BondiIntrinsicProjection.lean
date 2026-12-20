module

public import NullPenrose.Uniformization.BondiIntrinsic

/-!
# Symmetric tangent continuation of luminosity data

Both indices of the symmetric angular metric and the single index
of each current are projected onto the sky. These operations preserve
all physical values, regardless of the ambient extension.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Fields.GaugeExtension

open GeometricPullback
open NullPenrose.Characteristic NullPenrose.ShearedFit

def projected (w : Form) (i : Idx) : Coeff where
  val z := ∑ k, sphere i k z.2 * (w k).val z
  smooth := ContDiff.sum fun k _ =>
    (show ContDiff ℝ ∞ (fun z : Base3 => sphere i k z.2) by unfold sphere;fun_prop).mul
      (w k).smooth

lemma projected_eq (w : Form) (t : ℝ) (x : Sph) (i : Idx) :
    (projected w i).atPoint t x =
      (w i).atPoint t x - pt x i * ∑ k, pt x k * (w k).atPoint t x := by
  change ∑ k, sphere i k (pt x) * (w k).atPoint t x = _
  simp [sphere,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_assoc,← Finset.mul_sum]

lemma projected_fix (w : Form) (t : ℝ) (x : Sph)
    (h : ∑ i, pt x i * (w i).atPoint t x = 0) (i : Idx) :
    (projected w i).atPoint t x = (w i).atPoint t x := by
  rw [projected_eq,h,mul_zero,sub_zero]

lemma projected_normal (w : Form) (t : ℝ) (x : Sph) :
    ∑ i, pt x i * (projected w i).atPoint t x = 0 := by
  have h : ∑ i, pt x i * pt x i = 1 := pt_dot_self x
  simp only [projected_eq,mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul,h,
    one_mul,sub_self]

def average (g : Tensor) (i j : Idx) : Coeff where
  val z := ((g i j).val z + (g j i).val z) / 2
  smooth := ((g i j).smooth.add (g j i).smooth).div_const _

def screen (g : Tensor) (i j : Idx) : Coeff :=
  projected (fun k => projected (average g k) j) i

lemma screen_normal (g : Tensor) (t : ℝ) (x : Sph) (j : Idx) :
    ∑ i, pt x i * (screen g i j).atPoint t x = 0 :=
  projected_normal _ _ _

lemma screen_symmetric (g : Tensor) (t : ℝ) (x : Sph) (i j : Idx) :
    (screen g i j).atPoint t x = (screen g j i).atPoint t x := by
  simp only [Coeff.atPoint,screen,projected,average,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma screen_fix {X : Fields} {t : ℝ} {x : Sph} (h : X.InGauge t x) (i j : Idx) :
    (screen X.g i j).atPoint t x = (X.g i j).atPoint t x := by
  have ha (k l : Idx) : (average X.g k l).atPoint t x = (X.g k l).atPoint t x := by
    change ((X.g k l).atPoint t x + (X.g l k).atPoint t x) / 2 = _
    rw [h.1 l k]
    ring
  have he (k : Idx) :
      (projected (average X.g k) j).atPoint t x = (X.g k j).atPoint t x := by
    rw [projected_eq,ha]
    have hz : ∑ l, pt x l * (average X.g k l).atPoint t x = 0 := by
      simpa only [ha,fun l => h.1 k l] using h.2.1 k
    rw [hz,mul_zero,sub_zero]
  unfold screen
  rw [projected_eq]
  simp only [he,h.2.1,mul_zero,sub_zero]

end Luminosity.Fields.GaugeExtension

end NullPenrose.Uniformization.Bondi
end
