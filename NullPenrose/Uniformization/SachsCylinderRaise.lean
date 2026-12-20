module

public import NullPenrose.Uniformization.SachsCylinderLifts

/-!
# Reconstruction with the inverse angular metric

The ambient angular representation has one radial kernel. A tangent vector
is recovered by reading the null components and applying the inverse
metric to the three angular contractions.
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

namespace Cylinder.Foliation

open Jet
open Sachs.Metric (Dir Label)

variable {D : Cylinder} {a r : ℝ} {X : Fields} {L : D.Foliation a}

def evaluate (L : D.Foliation a) (r : ℝ) (x : Sph) (v : Event) : Event :=
  v.1 • L.frame .out (r,pt x) + v.2.1 • L.frame .inward (r,pt x) +
    ∑ i, v.2.2 i • L.frame (.axis i) (r,pt x)

def raised (L : D.Foliation a) (X : Fields) (r : ℝ) (x : Sph) (f : Event → ℝ) : Event :=
  (-f (L.frame .inward (r,pt x)),-f (L.frame .out (r,pt x)),
    (product X).liftForm r x (fun i => f (L.frame (.axis i) (r,pt x))))

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma qInv_pair (x : Sph) (i j : Idx) :
    ∑ k, (product X).qInv r x i k * (r^2 * (X.g j k).atPoint r x) = sphere j i (pt x) := by
  have hp := H.radius hr
  have he (a b : ℝ) : a / r^2 * (r^2 * b) = a * b := by field_simp
  simp only [Sachs.Metric.qInv,product_slice,he,H.regular.co_metric hr]

lemma qInv_symmetric (x : Sph) (i j : Idx) :
    (product X).qInv r x i j = (product X).qInv r x j i :=
  congrArg (· / r^2) (H.regular.co_symm hr x i j)

lemma inverse_pair (x : Sph) {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    (product X).liftForm r x (fun k => ∑ j, v j * (r^2 * (X.g j k).atPoint r x)) = v := by
  funext i
  simp only [Sachs.Metric.liftForm,Finset.mul_sum,mul_left_comm ((product X).qInv r x i _) (v _)]
  rw [Finset.sum_comm]
  have ht : ∑ j, pt x j * v j = 0 := hv
  have he (j : Idx) : v j * (pt x j * pt x i) = pt x i * (pt x j * v j) := by ring
  simp only [← Finset.mul_sum,H.qInv_pair hr,sphere,mul_sub,mul_ite,mul_one,mul_zero,
    he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,ht,mul_zero,sub_zero]

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
