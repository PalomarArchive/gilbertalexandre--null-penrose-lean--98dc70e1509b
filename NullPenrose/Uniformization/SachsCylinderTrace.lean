module

public import NullPenrose.Uniformization.SachsCylinderReconstruct

/-!
# Taking inverse contractions in the physical frame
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

variable {x : Sph} {T : Tetrad} (ht : T.Valid D.M (L.chart (r,pt x)))

include ht

lemma trace {B : Event → Event → ℝ} (hb : ∀ v, IsLinearMap ℝ (fun u => B u v))
    (hc : ∀ u, IsLinearMap ℝ (B u)) :
    T.trace B =
      -B (L.frame .out (r,pt x)) (L.frame .inward (r,pt x)) -
      B (L.frame .inward (r,pt x)) (L.frame .out (r,pt x)) +
      ∑ i, ∑ j, (product X).qInv r x i j * B
        (L.frame (.axis i) (r,pt x)) (L.frame (.axis j) (r,pt x)) := by
  let g := D.M.g (L.chart (r,pt x))
  let F := fun C => L.frame C (r,pt x)
  have he : T.trace B =
      -T.contract (g (F .inward)) (B (F .out)) -
      T.contract (g (F .out)) (B (F .inward)) +
      ∑ i, ∑ j, (product X).qInv r x i j *
        T.contract (g (F (.axis j))) (B (F (.axis i))) := by
    rw [Tetrad.trace,H.evaluate_linear hr x ht.hu (hb T.u),
      H.evaluate_linear hr x ht.hv (hb T.v),H.evaluate_linear hr x ht.hl (hb T.n),
      H.evaluate_linear hr x ht.hn (hb T.l)]
    simp only [g,F,Tetrad.contract,mul_add,mul_sub,mul_assoc,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  rw [he]
  simp only [g,F,ht.contract (H.joint.tangent hr x _) (hc _)]

lemma contract {f g : Event → ℝ} (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g) :
    T.contract f g = g (L.evaluate r x (L.raised X r x f)) := by
  have he := H.trace hr ht (B := fun a b => f a * g b)
    (fun _ => ⟨fun a b => by rw [hf.map_add,add_mul],
      fun c a => by rw [hf.map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]⟩)
    (fun _ => ⟨fun a b => by rw [hg.map_add,mul_add],
      fun c a => by rw [hg.map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]⟩)
  let w : Event →ₗ[ℝ] ℝ := ⟨⟨g,hg.map_add⟩,hg.map_smul⟩
  change T.trace (fun a b => f a * g b) = w _
  rw [he]
  simp only [evaluate,raised,map_add,map_smul,map_sum,Sachs.Metric.liftForm,smul_eq_mul,
    Finset.sum_mul,mul_assoc]
  simp only [show ∀ a, w a = g a from fun _ => rfl]
  rw [Finset.sum_comm (f := fun i j => (product X).qInv r x i j *
    (f (L.frame (.axis i) (r,pt x)) * g (L.frame (.axis j) (r,pt x))))]
  have h (i j : Idx) : (product X).qInv r x j i *
      (f (L.frame (.axis j) (r,pt x)) * g (L.frame (.axis i) (r,pt x))) =
      (product X).qInv r x i j *
      (f (L.frame (.axis j) (r,pt x)) * g (L.frame (.axis i) (r,pt x))) := by
    rw [H.qInv_symmetric hr]
  simp only [h]
  ring

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
