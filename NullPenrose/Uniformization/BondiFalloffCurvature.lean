module

public import NullPenrose.Uniformization.BondiFalloffShear

/-!
# Curvature through first order in inverse radius

The Ricci correction is the linearized derivative of the connection
plus a quadratic expression of strictly higher order. Tracing with
the cofactor separates the unit curvature and its first correction.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

namespace Falloff

variable {X : Fields} (P : Falloff X)

def ricciFirst (i j : Idx) (x : V3) :=
  ∑ l, (Ambient.deriv3 (Ambient.lower P.front) l l i j x -
    Ambient.deriv3 (Ambient.lower P.front) j l i l x)

def gaussFirst (x : V3) :=
  (∑ i, ∑ j, (Ambient.adj P.front i j x * sphere i j x +
    (if i = j then 1 else 0) * P.ricciFirst i j x)) / 2

def ricciDiff (X : Fields) (i j : Idx) (z : Base3) :=
  Ambient.ricci (metricPart X z.1) i j z.2 - sphere i j z.2

def gaussDiff (X : Fields) (z : Base3) :=
  (∑ i, ∑ j, (Ambient.adj (metricPart X z.1) i j z.2 * sphere i j z.2 +
    Ambient.inverse (metricPart X z.1) i j z.2 * ricciDiff X i j z)) / 2

lemma ricci (i j : Idx) : Leading 1 3 (ricciDiff X i j) (P.ricciFirst i j) := by
  have hd := Leading.three (C := fun r => Ambient.gamma (metricPart X r))
    (B := Ambient.lower P.front) P.gamma
  have hs (l : Idx) : Leading 1 3
      (fun z => Ambient.ricciSquare (Ambient.gamma (metricPart X z.1)) l i j z.2)
      (fun _ => 0) := by
    have hm := Leading.sum Finset.univ fun m =>
      ((P.gamma l l m).drop.lower.mul (P.gamma m i j).lower).sub
        ((P.gamma l j m).drop.lower.mul (P.gamma m i l).lower)
    simpa only [zero_mul,sub_zero,Finset.sum_const_zero] using! hm
  have h := Leading.sum Finset.univ fun l =>
    ((hd l l i j).sub (hd j l i l)).add (hs l)
  unfold ricciDiff
  simpa only [Ambient.ricci,add_sub_cancel_left,add_zero] using! h

lemma gauss : Leading 1 3 (gaussDiff X) P.gaussFirst :=
  (Leading.sum Finset.univ fun i => Leading.sum Finset.univ fun j =>
    (((Leading.adj (H := metricPart X) (A := P.front) P.perturbation i j).lower.lower).mul
      (Leading.round i j)).add ((P.inv i j).lower.lower.mul (P.ricci i j))).div 2

lemma gauss_eq (X : Fields) (r : ℝ) (x : Sph) :
    gaussDiff X (r,pt x) = X.curvature r x - 1 := by
  have hu : ∑ i, ∑ j, (if i = j then (1:ℝ) else 0) * sphere i j (pt x) = 2 := by
    have ht : ∑ i, pt x i * pt x i = 1 := pt_dot_self x
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp [sphere,Finset.sum_sub_distrib,ht]
    norm_num
  have he (i j : Idx) :
      Ambient.adj (metricPart X r) i j (pt x) * sphere i j (pt x) +
        Ambient.inverse (metricPart X r) i j (pt x) * ricciDiff X i j (r,pt x) =
      Ambient.inverse (metricPart X r) i j (pt x) * Ambient.ricci (metricPart X r) i j (pt x) -
        (if i = j then (1:ℝ) else 0) * sphere i j (pt x) := by
    simp only [Ambient.inverse,ricciDiff]
    ring
  simp only [gaussDiff,he,Finset.sum_sub_distrib,hu]
  unfold Fields.curvature Ambient.gauss metricPart
  ring

lemma curvature (x : Sph) : Power 1
    (fun r => r * (X.curvature r x - 1) - P.gaussFirst (pt x)) := by
  have h := P.gauss.error.value.along (pt x)
  simpa only [Power,along,gauss_eq,pow_one] using h

end Falloff

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
