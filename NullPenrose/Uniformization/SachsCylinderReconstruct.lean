module

public import NullPenrose.Uniformization.SachsCylinderRaise

/-!
# Metric duality and the null frame trace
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

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma reconstruct (x : Sph) {b : Event} (hb : Tan (pt x) b) :
    L.evaluate r x (L.raised X r x (D.M.g (L.chart (r,pt x)) b)) = b := by
  obtain ⟨v,hv,he⟩ := H.decompose hr x hb
  have ht (k : Idx) :
      D.M.g (L.chart (r,pt x)) b (L.frame (.axis k) (r,pt x)) =
        ∑ j, v j * (r^2 * (X.g j k).atPoint r x) := by
    rw [D.M.symm _ b,he]
    simp only [map_add,map_smul,map_sum,smul_eq_mul,
      D.M.symm _ (L.frame (.axis k) _) (L.frame .out _),
      D.M.symm _ (L.frame (.axis k) _) (L.frame .inward _),
      H.out_axis hr,H.in_axis hr,H.angular hr,mul_zero,zero_add]
    exact Finset.sum_congr rfl fun j _ => by rw [H.symmetric hr x k j]
  unfold evaluate raised
  rw [funext ht,H.inverse_pair hr x hv,D.M.symm _ b (L.frame .inward _),
    D.M.symm _ b (L.frame .out _)]
  exact he.symm

lemma evaluate_linear (x : Sph) {b : Event} (hb : Tan (pt x) b)
    {f : Event → ℝ} (hf : IsLinearMap ℝ f) :
    f b = -D.M.g (L.chart (r,pt x)) (L.frame .inward (r,pt x)) b * f (L.frame .out (r,pt x)) +
      -D.M.g (L.chart (r,pt x)) (L.frame .out (r,pt x)) b * f (L.frame .inward (r,pt x)) +
      ∑ i, ∑ j, (product X).qInv r x i j *
        D.M.g (L.chart (r,pt x)) (L.frame (.axis j) (r,pt x)) b * f (L.frame (.axis i) (r,pt x)) := by
  let g : Event →ₗ[ℝ] ℝ := ⟨⟨f,hf.map_add⟩,hf.map_smul⟩
  have he := congrArg g (H.reconstruct hr x hb)
  simp only [evaluate,raised,map_add,map_smul,map_sum,smul_eq_mul,Sachs.Metric.liftForm,
    Finset.sum_mul,D.M.symm _ b] at he
  exact he.symm

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
