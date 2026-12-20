module

public import NullPenrose.Uniformization.SachsCylinderRaychaudhuri

/-!
# Codazzi and mixed generator curvature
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

lemma double_out (x : Sph) (i j l : Idx) :
    (L.nabla X (some i) (L.move X (some j) .out) r x).2.2 l =
      (product X).DB r x i j l - pt x j * (product X).B r x i l +
        (∑ k, (product X).Γ r x i j k * (product X).B r x k l) +
        (X.w j).atPoint r x * (product X).B r x i l := by
  have he := Sachs.Metric.Regular.tangent_action (M := product X) (r := r) (v := (product X).B r x j) (x := x) (H.screen.B_tangent hr x j) i l
  simp only [nabla,H.move_ie hr,H.move_in hr,H.move_ij hr,Sachs.Metric.delta,Sachs.Metric.correction,zero_mul,
    add_zero,he,Sachs.Metric.DB,Finset.sum_sub_distrib]
  ring

theorem codazzi (x : Sph) (i j l : Idx) :
    (L.R X (some i) (some j) .out r x).2.2 l =
      (product X).DB r x i j l - (product X).DB r x j i l +
        (X.w j).atPoint r x * (product X).B r x i l - (X.w i).atPoint r x * (product X).B r x j l := by
  simp only [R,adjust,Prod.snd_sub,Prod.smul_snd,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    H.double_out hr,H.move_ie hr,H.screen.Γ_symm hr x j i]
  ring

lemma trace_codazzi (x : Sph) (i : Idx) :
    ∑ j, (L.R X (some j) (some i) .out r x).2.2 j =
      shearDiv ((product X).slice.atRadius r) ((product X).slice.dot.atRadius r) i (pt x) +
        (X.w i).atPoint r x * (2 / r) - ∑ j, (X.w j).atPoint r x * (product X).B r x i j := by
  simp only [H.codazzi hr,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    H.screen.DB_divergence hr,H.screen.DB_trace hr,← Finset.mul_sum,H.screen.B_trace hr,sub_zero]

lemma mixed_generator (x : Sph) (i : Idx) :
    (L.R X none (some i) .out r x).1 =
      _root_.deriv (fun t => (X.w i).atPoint t x) r - AngularFrame.D i (L.acceleration r) x +
        ∑ j, (X.w j).atPoint r x * (product X).B r x i j := by
  have hd : Sachs.Metric.delta none (fun t y => (L.move X (some i) .out t y).1) r x =
      _root_.deriv (fun t => (X.w i).atPoint t x) r := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [lt_mem_nhds hr] with t ht
    exact congrArg Prod.fst (H.move_ie ht x i)
  rw [R,show L.adjust X none (some i) .out r x = 0 from rfl,sub_zero,Prod.fst_sub,nabla,nabla]
  simp only [Sachs.Metric.delta] at hd
  simp only [hd,Sachs.Metric.delta,H.move_ie hr,H.move_ee hr,H.move_ij hr,H.move_ei hr,H.move_in hr,
    H.move_en hr,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,
    mul_comm ((product X).B r x i _)]
  ring

/-- The angular connection equation before multiplying by r². -/
theorem ricci_LA (x : Sph) (i : Idx) :
    L.ricciLA X r x i = _root_.deriv (fun t => (X.w i).atPoint t x) r +
      (2 / r) * (X.w i).atPoint r x +
      shearDiv ((product X).slice.atRadius r) ((product X).slice.dot.atRadius r) i (pt x) -
        AngularFrame.D i (L.acceleration r) x := by
  rw [ricciLA,H.trace_codazzi hr,H.mixed_generator hr]
  ring


theorem connection_equation (x : Sph) (i : Idx) :
    2 * r * (X.w i).atPoint r x + r ^ 2 * (X.w.dot i).atPoint r x =
      r ^ 2 * (-X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) +
        (X.J i).atPoint r x) := by
  have hd : AngularFrame.D i (L.acceleration r) x =
      Sobolev.tangentD i (X.kappa r) (pt x) := by
    rw [show L.acceleration r = fun y => X.kappa r (pt y) from funext fun y =>
      (H.kappa hr y).symm]
    exact AngularFrame.D_trace i x ((X.kappa_cont Sachs.exponent r).differentiable one_ne_zero _)
  rw [(H.readings hr x).2.2 i,H.ricci_LA hr,hd,((X.w i).point_deriv r x).deriv,
    Fields.divShear,product_slice,show X.w.dot i = (X.w i).dot from rfl]
  have hp := H.radius hr
  field_simp
  ring

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
