module

public import NullPenrose.Characteristic.SpinAngular

/-!
# Levi-Civita connection of the sheared collar

The symmetric coefficients satisfy the Koszul identity with the actual
differential of the Lorentz metric. In particular the rulings are affine
null geodesics, with the prescribed normal connection and transverse
Weingarten map.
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

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Data

variable (D : Data)

lemma h_eq {z : Base} {a : Event} (ha : Tan z.2 a) :
    D.h z a = D.W z ⬝ᵥ a.2.2 := tproj_dot_tan ha _

lemma V_eq_derivative (z : Base) {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    D.V z v = tproj z.2 (fderiv ℝ D.frameE z (1,0) v) := by
  rw [V, Polar.velocity, tangentPart_apply, Screen.proj_eq hv]
  rfl

lemma angular_connection {z : Base} (hx : z.2 ∈ S2) (a : Event) {b : Event}
    (hb : Tan z.2 b) :
    (D.connection z a b).2.2 =
      D.screenDerivative z a.2.2 b.2.2 +
        a.1 • D.V z b.2.2 + b.1 • D.V z a.2.2 +
        a.2.1 • D.transShape z (D.frameE z b.2.2) +
        b.2.1 • D.transShape z (D.frameE z a.2.2) +
        (a.2.1 * b.1 + b.2.1 * a.1) • D.w z := by
  have he : foot a = a.1 • ((1,0) : Base) + (0,a.2.2) := by simp [foot]
  have hv : tangentMap z.2 (fderiv ℝ D.frameE z (1,0) b.2.2) = D.V z b.2.2 :=
    (tangentMap_apply _ _).trans (D.V_eq_derivative z hb).symm
  have hw : tangentMap z.2 (D.w z) = D.w z :=
    (tangentMap_apply _ _).trans (Screen.proj_eq (D.w_tan hx))
  have hp (u : V3) : tangentMap z.2 (D.transShape z u) = D.transShape z u :=
    (tangentMap_apply _ _).trans (Screen.proj_eq ((D.transShape_plane hx).tangent _))
  simp only [connection, proj, liftJet, horizontal, spin, G, F, D.lift_origin,
    Prod.snd_add, screenDerivative, he, ← tangentMap_apply, map_add, map_smul,
    add_apply, smul_apply, hv, hw, hp]
  module

lemma torsion_free {z : Base} (hz : D.Tube z) {a b : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) : D.connection z a b = D.connection z b a := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [connection, proj, liftJet, horizontal, spin, G, D.lift_origin,
      Prod.fst_add, D.h_eq ha, D.h_eq hb, add_dotProduct, smul_dotProduct,
      D.w_dot hz ha, D.w_dot hz hb, smul_eq_mul]
    rw [D.transShape_symm (z := z)]
    ring
  · simp only [connection, proj, liftJet, horizontal, spin, F, D.lift_origin,
      Prod.fst_add, Prod.snd_add, D.h_eq ha, D.h_eq hb, sub_dotProduct, smul_dotProduct,
      D.w_dot hz ha, D.w_dot hz hb, D.V_eq hz ha, D.V_eq hz hb, smul_eq_mul]
    rw [D.shape_symm hz]
    ring
  · rw [D.angular_connection hz.1 _ hb, D.angular_connection hz.1 _ ha, D.screen_symm hz ha hb]
    module

/-- The four-dimensional Koszul formula, using directions transported
by the round product connection. -/
theorem koszul {z : Base} (hz : D.Tube z) {a b c : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hc : Tan z.2 c) :
    2 * flat (D.connection z a b) (D.lift (atH z) c) =
      fderiv ℝ (fun y => D.metric y b c) (atH z) a +
      fderiv ℝ (fun y => D.metric y a c) (atH z) b -
      fderiv ℝ (fun y => D.metric y a b) (atH z) c := by
  rw [D.compatible hz.1, D.compatible hz.1, D.compatible hz.1,
    D.torsion_free hz hb ha, D.torsion_free hz hc ha, D.torsion_free hz hc hb]
  ring

theorem geodesic (z : Base) : D.connection z ell ell = 0 := by
  simp [connection, proj, liftJet, horizontal, ell, spin, F, G, h, D.lift_origin, tproj]

lemma ruling (z : Base) (v : V3) :
    D.connection z (horizontal v) ell = (D.twist z ⬝ᵥ v, 0, D.V z v) := by
  simp [connection, proj, liftJet, horizontal, ell, spin, F, h, D.lift_origin, tproj]

lemma transverse (z : Base) (v : V3) :
    D.connection z (horizontal v) other =
      (0, -(D.twist z ⬝ᵥ v), D.transShape z (D.frameE z v)) := by
  simp [connection, proj, liftJet, horizontal, other, spin, G, h, D.lift_origin, tproj]

lemma torsion (z : Base) {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    -flat (D.connection z (horizontal v) ell) (D.lift (atH z) other) = D.W z ⬝ᵥ v := by
  simp [D.ruling, D.lift_origin, other, Collar.Fields.flat, twist, tproj_dot_tan hv]

lemma expansion {z : Base} (hz : D.Tube z) {U : Fin 2 → V3}
    (F : Frame (U 0) (U 1) z.2) :
    (∑ i, flat (D.connection z (horizontal (D.invE z (U i))) other) (horizontal (U i))) =
      D.p z := by
  rw [Fin.sum_univ_two, D.transverse, D.transverse, D.frame_inv hz F.hux,
    D.frame_inv hz F.hvx, p, Screen.tr_eq F]
  simp only [horizontal, Collar.Fields.flat]
  ring

end Data

end Horizon

end

end NullPenrose.ShearedFit
