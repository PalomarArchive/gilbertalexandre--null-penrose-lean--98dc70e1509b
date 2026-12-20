module

public import NullPenrose.Uniformization.SachsCylinderIncomingForm

/-!
# Raychaudhuri equation for the measured sections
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

open AngularFrame (D)
open Sachs.Metric (correction)

lemma trace_radial (B : Label) (x : Sph) {f : ℝ → ℝ} {df : ℝ}
    (he : ∀ t > a, ∑ i, (L.move X (some i) B t x).2.2 i = f t) (hd : HasDerivAt f df r) :
    ∑ i, Sachs.Metric.delta none (fun t y => (L.move X (some i) B t y).2.2 i) r x = df := by
  have h (i : Idx) : DifferentiableAt ℝ (fun t => (L.move X (some i) B t x).2.2 i) r := by
    have ht := (H.joint.extension_cont X (some i) B (z := (r,pt x))
      (H.radius hr).ne').differentiableAt one_ne_zero
    exact (hasDerivAt_pi.mp (Jet.radial r (pt x) ht).snd.snd i).differentiableAt
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h i).hasDerivAt).unique
    (hd.congr_of_eventuallyEq ((lt_mem_nhds hr).mono fun t ht => he t ht))

lemma expansion_radial (x : Sph) :
    ∑ i, Sachs.Metric.delta none (fun t y => (L.move X (some i) .out t y).2.2 i) r x = -2 / r ^ 2 := by
  apply H.trace_radial hr .out x (f := fun t => 2/t)
  · intro t ht
    simp only [H.move_ie ht]
    exact H.screen.B_trace ht x
  simpa using! (hasDerivAt_const r (2:ℝ)).div (hasDerivAt_id' r) (H.radius hr).ne'

lemma pressure_radial (x : Sph) :
    ∑ i, Sachs.Metric.delta none (fun t y => (L.move X (some i) .inward t y).2.2 i) r x =
      X.pressure.dot.atPoint r x := by
  apply H.trace_radial hr .inward x _ (X.pressure.point_deriv r x)
  intro t ht
  simp only [H.move_in ht,H.C_trace ht]

lemma outgoing_curvature (x : Sph) (i l : Idx) :
    (L.R X (some i) none .out r x).2.2 l =
      L.acceleration r x * (product X).B r x i l -
      (Sachs.Metric.delta none (fun t y => (L.move X (some i) .out t y).2.2 l) r x +
        ∑ j, (product X).B r x i j * (product X).B r x j l) := by
  have hd : Sachs.Metric.delta (some i) (fun t y => (L.move X none .out t y).2.2 l) r x = 0 := by
    simp only [Sachs.Metric.delta,H.move_ee hr,Pi.zero_apply,AngularFrame.D_const]
  simp only [R,adjust,sub_zero,nabla,Prod.snd_sub,Pi.sub_apply,H.move_ee hr,
    H.move_ie hr,H.move_ei hr,correction,hd,Pi.zero_apply,zero_mul,mul_zero,zero_add,
    add_zero,Finset.sum_const_zero]

theorem ricci_LL (x : Sph) :
    L.ricciLL X r x = 2 / r * L.acceleration r x -
      traceSq (X.g.atRadius r) (X.g.dot.atRadius r) (pt x) := by
  simp only [ricciLL,H.outgoing_curvature hr,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,H.screen.B_trace hr,H.expansion_radial hr,H.screen.B_square hr,product_slice]
  ring

theorem kappa (x : Sph) : X.kappa r (pt x) = L.acceleration r x := by
  have he := (H.readings hr x).1
  rw [H.ricci_LL hr] at he
  have hp := H.radius hr
  rw [Fields.kappa,show X.j.atRadius r (pt x) = X.j.atPoint r x from rfl,he]
  field_simp
  ring

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
