module

public import NullPenrose.Characteristic.SpinOptics

/-!
# A regular Lorentzian extension of arbitrary sheared levels

In the transverse coordinate the screen coframe starts with the specified
symmetric shape. The angular shift has first jet twice the raised torsion.
The determinant is positive on an open neighborhood of the entire closed
tube. The explicit inverse identifies the signature on every tangent
space there.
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

def screenInverse (x : V3) (A : Endo) : Endo :=
  (Screen.det x A)⁻¹ • Tensor.adjugate x A

lemma screen_plane {x : V3} (hx : x ∈ S2) (A : Endo) :
    PlaneMap x (screenInverse x A) :=
  plane_smul (plane_project hx _) _

lemma screen_block {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
    {A : Endo} (hA : PlaneMap x A) : block U (screenInverse x A) = inverse (block U A) := by
  rw [screenInverse, block_smul, block_adjugate F, map_det F hA]
  rfl

lemma screen_left {x : V3} (hx : x ∈ S2) {A : Endo} (hA : PlaneMap x A)
    (hd : Screen.det x A ≠ 0) {v : V3} (hv : v ⬝ᵥ x = 0) :
    screenInverse x A (A v) = v := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have F := axes_frame (θ,φ)
  refine map_one F (plane_comp (screen_plane hx _) hA) ?_ hv
  rw [block_comp F _ _ (fun _ => hA.tangent _), screen_block F hA, inverse_left]
  rwa [map_det F hA] at hd

lemma screen_right {x : V3} (hx : x ∈ S2) {A : Endo} (hA : PlaneMap x A)
    (hd : Screen.det x A ≠ 0) {v : V3} (hv : v ⬝ᵥ x = 0) :
    A (screenInverse x A v) = v := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have F := axes_frame (θ,φ)
  have hi := screen_plane hx A
  refine map_one F (plane_comp hA hi) ?_ hv
  rw [block_comp F _ _ (fun _ => hi.tangent _), screen_block F hA, inverse_right]
  rwa [map_det F hA] at hd

lemma foot_C2 : ContDiff ℝ 2 foot := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)

namespace Data

variable (D : Data)

def ramp (y : Event) : Endo :=
  D.frameE (foot y) + y.2.1 • ((D.transShape (foot y)).comp (D.frameE (foot y)))

def shift (y : Event) : V3 := (2 * y.2.1) • D.w (foot y)

def lift (y a : Event) : Spin :=
  (a.1, a.2.1, D.ramp y a.2.2 + a.1 • D.shift y)

def lower (y : Event) (v : Spin) : Event :=
  (v.1, v.2.1, screenInverse y.2.2 (D.ramp y) (v.2.2 - v.1 • D.shift y))

def metric (y a b : Event) : ℝ := flat (D.lift y a) (D.lift y b)

def domain : Set Event := {y | 0 < Screen.det y.2.2 (D.ramp y)}

lemma ramp_plane {y : Event} (hy : y.2.2 ∈ S2) : PlaneMap y.2.2 (D.ramp y) := by
  have he : PlaneMap y.2.2 (D.frameE (foot y)) := D.frameE_plane (z := foot y) hy
  have hp : PlaneMap y.2.2 (D.transShape (foot y)) := D.transShape_plane (z := foot y) hy
  exact ⟨fun _ => by simp [ramp, add_dotProduct, smul_dotProduct, he.tangent, hp.tangent],
    by simp [ramp, he.normal]⟩

lemma shift_tan {y : Event} (hy : y.2.2 ∈ S2) : D.shift y ⬝ᵥ y.2.2 = 0 := by
  erw [shift, smul_dotProduct, D.w_tan (z := foot y) hy, smul_zero]

lemma lift_tan {y : Event} (hy : y.2.2 ∈ S2) (a : Event) : Tan y.2.2 (D.lift y a) := by
  simp [Tan, lift, add_dotProduct, smul_dotProduct, (D.ramp_plane hy).tangent, D.shift_tan hy]

lemma lower_tan {y : Event} (hy : y.2.2 ∈ S2) (v : Spin) : Tan y.2.2 (D.lower y v) :=
  (screen_plane hy _).tangent _

lemma lift_add (y a b : Event) : D.lift y (a + b) = D.lift y a + D.lift y b := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [lift, Prod.fst_add, Prod.snd_add, add_smul, map_add]
  abel

lemma lift_smul (y a : Event) (r : ℝ) : D.lift y (r • a) = r • D.lift y a := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [lift, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_smul, smul_eq_mul]

lemma lower_lift {y : Event} (hy : y.2.2 ∈ S2) (hd : y ∈ D.domain)
    {a : Event} (ha : Tan y.2.2 a) : D.lower y (D.lift y a) = a := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [lower, lift, add_sub_cancel_right]
  exact screen_left hy (D.ramp_plane hy) (ne_of_gt hd) ha

lemma lift_lower {y : Event} (hy : y.2.2 ∈ S2) (hd : y ∈ D.domain)
    {v : Spin} (hv : Tan y.2.2 v) : D.lift y (D.lower y v) = v := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [lower, lift]
  rw [screen_right hy (D.ramp_plane hy) (ne_of_gt hd), sub_add_cancel]
  rw [sub_dotProduct, smul_dotProduct, D.shift_tan hy, smul_zero, sub_zero]
  exact hv

lemma ramp_C2 : ContDiff ℝ 2 D.ramp :=
  (D.frameE_C2.comp foot_C2).add ((contDiff_fst.comp contDiff_snd).smul
    ((D.transShape_C2.comp foot_C2).clm_comp (D.frameE_C2.comp foot_C2)))

lemma shift_C2 : ContDiff ℝ 2 D.shift :=
  ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).smul (D.w_C2.comp foot_C2))

lemma lift_C2 (a : Event) : ContDiff ℝ 2 (fun y => D.lift y a) :=
  contDiff_const.prodMk (contDiff_const.prodMk
    ((D.ramp_C2.clm_apply contDiff_const).add ((contDiff_const (c := a.1)).smul D.shift_C2)))

lemma metric_C2 (a b : Event) : ContDiff ℝ 2 (fun y => D.metric y a b) :=
  (contDiff_const (c := -(a.1 * b.2.1 + a.2.1 * b.1))).add (contDiff_dot (D.lift_C2 a).snd.snd (D.lift_C2 b).snd.snd)

lemma open_domain : IsOpen D.domain :=
  isOpen_lt continuous_const
    (Screen.det_smooth (contDiff_snd.comp contDiff_snd) D.ramp_C2).continuous

lemma ramp_origin (z : Base) : D.ramp (atH z) = D.frameE z := by simp [ramp, atH, foot]
lemma shift_origin (z : Base) : D.shift (atH z) = 0 := by simp [shift, atH]

lemma lift_origin (z : Base) (a : Event) :
    D.lift (atH z) a = (a.1, a.2.1, D.frameE z a.2.2) := by
  rw [lift, D.ramp_origin, D.shift_origin, smul_zero, add_zero]

lemma mem_domain {z : Base} (hz : D.Tube z) : atH z ∈ D.domain := by
  change 0 < Screen.det z.2 (D.ramp (atH z))
  rw [D.ramp_origin, D.det_frameE hz]
  exact D.volume_pos _

lemma metric_origin (z : Base) (a b : Event) :
    D.metric (atH z) a b = -(a.1 * b.2.1 + a.2.1 * b.1) +
      D.frameE z a.2.2 ⬝ᵥ D.frameE z b.2.2 := by
  rw [metric, D.lift_origin, D.lift_origin]
  rfl

lemma metric_symm (y a b : Event) : D.metric y a b = D.metric y b a := by
  rw [metric, metric, Collar.Fields.flat, Collar.Fields.flat, dotProduct_comm]
  ring

lemma metric_add (y a b c : Event) :
    D.metric y (a + b) c = D.metric y a c + D.metric y b c := by
  simp only [metric, D.lift_add, Collar.Fields.flat, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

lemma metric_smul (y a b : Event) (r : ℝ) :
    D.metric y (r • a) b = r * D.metric y a b := by
  simp only [metric, D.lift_smul, Collar.Fields.flat, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
  ring

theorem lorentz (y a : Event) :
    D.metric y a a = -((D.lift y a).1 + (D.lift y a).2.1) ^ 2 / 2 +
      ((D.lift y a).1 - (D.lift y a).2.1) ^ 2 / 2 +
      (D.lift y a).2.2 ⬝ᵥ (D.lift y a).2.2 := by
  rw [metric, Collar.Fields.flat]
  ring

end Data

end Horizon

end

end NullPenrose.ShearedFit
