module

public import NullPenrose.Uniformization.SachsCylinderMixed

/-!
# Angular Gauss equation and its trace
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

lemma double_angular (x : Sph) (i j k l : Idx) :
    (L.nabla X (some i) (L.move X (some j) (.axis k)) r x).2.2 l =
      (product X).intrinsicTerm r x i j k l + L.incomingForm r x j k * (product X).B r x i l +
        (product X).outgoing r x j k * L.C X r x i l - sphere i k (pt x) * sphere j l (pt x) -
        pt x j * (product X).L r x i k l - pt x k * ((product X).Γ r x j i l + (product X).Γ r x i j l) := by
  simp only [nabla,Sachs.Metric.delta,Sachs.Metric.correction,H.move_ij hr,H.move_ie hr,H.move_in hr,H.screen.action_L hr]
  rw [Sachs.Metric.D_L,Sachs.Metric.L_eq,Sachs.Metric.L_eq,Sachs.Metric.intrinsicTerm,deriv3]
  rw [show sphere j i (pt x) = sphere i j (pt x) by simp [sphere,eq_comm,mul_comm]]
  unfold Sachs.Metric.Γ
  ring

theorem gauss_equation (x : Sph) (i j k l : Idx) :
    (L.R X (some i) (some j) (.axis k) r x).2.2 l =
      (product X).intrinsic r x i j k l + L.incomingForm r x j k * (product X).B r x i l +
        (product X).outgoing r x j k * L.C X r x i l - L.incomingForm r x i k * (product X).B r x j l -
        (product X).outgoing r x i k * L.C X r x j l := by
  simp only [R,adjust,Prod.snd_sub,Prod.smul_snd,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,H.double_angular hr,H.move_ij hr,Sachs.Metric.intrinsic]
  ring

lemma screen_trace (x : Sph) (j k : Idx) :
    L.screenRic X r x j k = Ambient.ricci ((product X).slice.atRadius r-sphere) k j (pt x) +
      L.incomingForm r x j k * (2/r) + (product X).outgoing r x j k * X.pressure.atPoint r x -
        (∑ i, L.incomingForm r x i k * (product X).B r x j i) -
        (∑ i, (product X).outgoing r x i k * L.C X r x j i) := by
  simp only [screenRic,H.gauss_equation hr,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,H.screen.intrinsic_trace hr,H.screen.B_trace hr,H.C_trace hr]

theorem gauss_trace (x : Sph) :
    (∑ j, ∑ k, (product X).qInv r x j k * L.screenRic X r x j k) / 2 =
      Ambient.gauss ((product X).slice.atRadius r-sphere) x / r ^ 2 +
      2 / r * X.pressure.atPoint r x - ∑ i, ∑ j, L.C X r x i j * (product X).B r x j i := by
  have hb : ∑ j, ∑ k, (product X).qInv r x j k * (product X).outgoing r x j k = 2 / r := H.screen.B_trace hr x
  have hc : ∑ j, ∑ k, (product X).qInv r x j k * L.incomingForm r x j k = X.pressure.atPoint r x := H.C_trace hr x
  have he : ∑ j, ∑ i, (product X).B r x i j * L.C X r x j i =
      ∑ i, ∑ j, L.C X r x i j * (product X).B r x j i := by
    simp only [mul_comm ((product X).B r x _ _)]
  simp only [H.screen_trace hr,mul_sub,mul_add,
    ← mul_assoc ((product X).qInv _ _ _ _) (L.incomingForm _ _ _ _),
    ← mul_assoc ((product X).qInv _ _ _ _) ((product X).outgoing _ _ _ _),
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,H.screen.qInv_ricci hr,hb,hc]
  rw [Sachs.Metric.Regular.mixed_trace (product X) r x (L.incomingForm r x) ((product X).B r x),
    Sachs.Metric.Regular.mixed_trace (product X) r x ((product X).outgoing r x) (L.C X r x)]
  change (2 * Ambient.gauss _ _ / r ^ 2 + X.pressure.atPoint r x * (2/r) + 2/r * X.pressure.atPoint r x -
    (∑ j, ∑ i, L.C X r x i j * (product X).B r x j i) - (∑ j, ∑ i, (product X).B r x i j * L.C X r x j i)) / 2 = _
  rw [he,Finset.sum_comm (f := fun j i => L.C X r x i j * (product X).B r x j i)]
  ring


end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
