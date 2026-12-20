module

public import NullPenrose.Uniformization.SachsCylinderDEC

/-!
# The full matter inequality from physical dominant energy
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

lemma dual_square (x : Sph) :
    ∑ i, ∑ j, (product X).qInv r x i j *
      ((X.J i).atPoint r x * (X.J j).atPoint r x) = X.square X.J r x / r ^ 2 := by
  have he (i : Idx) : ∑ j, (product X).qInv r x i j * (X.J j).atPoint r x =
      Ambient.up (X.g.atRadius r) (X.J.atRadius r) i (pt x) / r^2 :=
    (product X).liftForm_eq r x (X.J.atRadius r) i (H.J_normal hr x)
  simp only [mul_left_comm ((product X).qInv _ _ _ _) ((X.J _).atPoint r x),← Finset.mul_sum,
    he,mul_div_assoc,Finset.sum_div,Fields.square]

lemma dual_norm (x : Sph) {T : Tetrad} (ht : T.Valid D.M (L.chart (r,pt x)))
    {f : Event → ℝ} (hf : IsLinearMap ℝ f)
    (hl : f (L.frame .out (r,pt x)) = 2 * X.j.atPoint r x)
    (hn : f (L.frame .inward (r,pt x)) = X.e.atPoint r x)
    (hu : ∀ i, f (L.frame (.axis i) (r,pt x)) = (X.J i).atPoint r x) :
    T.contract f f = X.square X.J r x / r ^ 2 - 4 * X.j.atPoint r x * X.e.atPoint r x := by
  change T.trace (fun u v => f u * f v) = _
  rw [H.trace hr ht
    (fun _ => ⟨fun a b => by rw [hf.map_add,add_mul],
      fun c a => by rw [hf.map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]⟩)
    (fun _ => ⟨fun a b => by rw [hf.map_add,mul_add],
      fun c a => by rw [hf.map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]⟩)]
  simp only [hl,hn,hu,H.dual_square hr]
  ring

theorem cone (hd : D.Dominant) (x : Sph) :
    0 ≤ X.j.atPoint r x ∧ 0 ≤ X.e.atPoint r x ∧
      X.square X.J r x ≤ 4 * r ^ 2 * (X.j.atPoint r x * X.e.atPoint r x) := by
  obtain ⟨u,v,hv,hp⟩ := hd _ (L.height _ hr _ (pt_mem_S2 x)).le _ (pt_mem_S2 x)
  let T := Tetrad.standard u v
  let y := L.chart (r,pt x)
  let l := L.frame .out (r,pt x)
  let f := T.einstein D.M 0 y l
  have ht : T.Valid D.M y := hv
  have hf : IsLinearMap ℝ f := T.einstein_last D.M y 0 l
  have hm (b : Event) (h : D.causal (L.time r (pt x)) (pt x) b) : 0 ≤ f b := by
    change 0 ≤ (Tetrad.standard u v).einstein D.M 0 y (L.frame .out (r,pt x)) b
    rw [H.joint.out hr,(T.einstein_first D.M y 0 b).map_smul,smul_eq_mul,
      Tetrad.einstein_standard]
    exact mul_nonneg (L.increasing _ hr _ (pt_mem_S2 x)).le (hp b h)
  have hc := causal_contraction ht hf (fun b h => hm b (future_standard (L.split hr x) h))
  obtain ⟨S,hS,hj,he,hJ⟩ := H.source r hr x
  have heq (b : Event) : f b =
      S.einstein D.M 0 (L.point r (pt x)) (L.speed r (pt x) • ell) b := by
    unfold f l
    rw [H.joint.out hr,show y = L.point r (pt x) from rfl,hS.einstein_eq ht]
  have hl : f (L.frame .out (r,pt x)) = 2 * X.j.atPoint r x := by
    rw [heq,H.joint.out hr]
    exact hj
  have hn := (heq (L.frame .inward (r,pt x))).trans he
  have hu (i : Idx) : f (L.frame (.axis i) (r,pt x)) = (X.J i).atPoint r x := by
    have ht := hJ (basis i)
    rw [Sobolev.ContinuousGradient.coordinate_dot] at ht
    rw [heq,H.joint.axis hr]
    exact ht
  have h₁ := hm _ (H.causal_out hr x)
  rw [hl] at h₁
  refine ⟨by linarith only [h₁],hn ▸ hm _ (H.causal_in hr x),?_⟩
  rw [H.dual_norm hr x ht hf hl hn hu] at hc
  have hr' := H.radius hr
  field_simp at hc
  linarith only [hc]

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
