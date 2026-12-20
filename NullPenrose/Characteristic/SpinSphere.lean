module

public import NullPenrose.Characteristic.ShearedInvariant
public import NullPenrose.ShearedComplete.MetricIncoming
public import NullPenrose.Characteristic.CollarCurvature

/-!
# Tangent endomorphisms and the oriented screen

The screen of a null tetrad is the pullback of the round tangent bundle.
All linear maps below are represented on the ambient Euclidean space.
Inversion and self-adjointness are only used on the tangent planes.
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

abbrev Event := Collar.E
abbrev Spin := Collar.E

/-- Endomorphisms of a round tangent plane represented by projection
on both sides. -/
structure PlaneMap (x : V3) (A : Endo) : Prop where
  tangent : ∀ v, A v ⬝ᵥ x = 0
  normal : A x = 0

lemma plane_project {x : V3} (hx : x ∈ S2) (A : Endo) : PlaneMap x (tangentPart x A) := by
  have h : tproj x x = 0 := by simp [tproj, show x ⬝ᵥ x = 1 from hx]
  exact ⟨fun _ => tproj_tangent hx _, by rw [tangentPart_apply, h, map_zero]; simp [tproj]⟩

lemma plane_dual {x : V3} {A : Endo} (h : PlaneMap x A) : PlaneMap x (dual A) := by
  refine ⟨fun v => by rw [dual_dot, h.normal, zero_dotProduct], ?_⟩
  ext i
  exact h.tangent _

lemma plane_comp {x : V3} {A B : Endo} (h : PlaneMap x A) (k : PlaneMap x B) :
    PlaneMap x (A.comp B) :=
  ⟨fun _ => h.tangent _, by rw [ContinuousLinearMap.comp_apply, k.normal, map_zero]⟩

lemma plane_smul {x : V3} {A : Endo} (h : PlaneMap x A) (c : ℝ) :
    PlaneMap x (c • A) :=
  ⟨fun _ => by rw [smul_apply, smul_dotProduct, h.tangent, smul_zero],
    by rw [smul_apply, h.normal, smul_zero]⟩

lemma plane_tangentPart {x : V3} {A : Endo} (h : PlaneMap x A) : tangentPart x A = A := by
  ext v : 1
  simp [tangentPart_apply, tproj, h.normal, h.tangent]

lemma plane_self {x : V3} {A : Endo} (h : PlaneMap x A) (v : V3) :
    A (tproj x v) = A v := by simp [tproj, h.normal]

lemma turn_skew (x a b : V3) :
    crossProduct x a ⬝ᵥ b = -(a ⬝ᵥ crossProduct x b) := by
  rw [dot3, dot3, cross_apply, cross_apply]
  simp
  ring

lemma turn_tan (x a : V3) : crossProduct x a ⬝ᵥ x = 0 := by
  rw [dotProduct_comm, dot_self_cross]

lemma turn_turn {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) :
    crossProduct x (crossProduct x a) = -a := by
  rw [← cross_anticomm _ x, cross_cross_eq_smul_sub_smul, ha, show x ⬝ᵥ x = 1 from hx,
    zero_smul, one_smul, sub_zero]

lemma cross_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : WithTop ℕ∞} {f g : X → V3} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k fun y => crossProduct (f y) (g y) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [cross_apply] <;> fun_prop

section Frame

variable {u v x : V3} (F : Frame u v x)
include F

lemma decompose {w : V3} (hw : w ⬝ᵥ x = 0) : w = (w ⬝ᵥ u) • u + (w ⬝ᵥ v) • v := by
  simpa only [hw,zero_smul,add_zero] using F.decomp w

lemma tangent_ext {w z : V3} (hw : w ⬝ᵥ x = 0) (hz : z ⬝ᵥ x = 0)
    (hu : w ⬝ᵥ u = z ⬝ᵥ u) (hv : w ⬝ᵥ v = z ⬝ᵥ v) : w = z := by
  rw [decompose F hw, hu, hv, ← decompose F hz]

lemma turn_u : crossProduct x u = v := by
  rw [← F.hx, cross_cross_eq_smul_sub_smul, F.hu, dotProduct_comm v u, F.huv,
    zero_smul, one_smul, sub_zero]

lemma turn_v : crossProduct x v = -u := by
  rw [← F.hx, cross_cross_eq_smul_sub_smul, F.huv, F.hv, zero_smul, one_smul, zero_sub]

lemma turn_left (a : V3) : crossProduct x a ⬝ᵥ u = -(a ⬝ᵥ v) := by
  rw [turn_skew, turn_u F]

lemma turn_right (a : V3) : crossProduct x a ⬝ᵥ v = a ⬝ᵥ u := by
  rw [turn_skew, turn_v F, dotProduct_neg, neg_neg]

lemma turn_bilinear (a b : V3) :
    crossProduct x a ⬝ᵥ b = a ⬝ᵥ u * (b ⬝ᵥ v) - a ⬝ᵥ v * (b ⬝ᵥ u) := by
  rw [F.dot_eq, turn_left F, turn_right F, turn_tan]
  ring

lemma tangent_triple {a b c : V3} (ha : a ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0) (hc : c ⬝ᵥ x = 0) :
    crossProduct a b ⬝ᵥ c = 0 := by
  have ht : crossProduct v u = -x := by rw [← cross_anticomm, F.hx]
  rw [decompose F ha, decompose F hb]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
    F.hx, ht, smul_zero, zero_add, add_zero, add_dotProduct, smul_dotProduct,
    neg_dotProduct, dotProduct_comm x c, hc, neg_zero, smul_zero]

end Frame

section Block

variable {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
include F

lemma map_ext {A B : Endo} (ha : PlaneMap x A) (hb : PlaneMap x B)
    (he : block U A = block U B) : A = B := by
  have h (i : Fin 2) : A (U i) = B (U i) :=
    tangent_ext F (ha.tangent _) (hb.tangent _)
      (congrArg (fun M : M2 => M 0 i) he) (congrArg (fun M : M2 => M 1 i) he)
  ext w : 1
  rw [F.decomp w]
  simp [h, ha.normal, hb.normal]

lemma map_one {A : Endo} (h : PlaneMap x A) (he : block U A = 1)
    {w : V3} (hw : w ⬝ᵥ x = 0) : A w = w := by
  have hp := block_apply F A hw
  rw [he, Matrix.one_mulVec] at hp
  exact tangent_ext F (h.tangent _) hw (congrFun hp 0) (congrFun hp 1)

lemma map_dual {A : Endo} (h : PlaneMap x A) (he : (block U A)ᵀ = block U A) :
    dual A = A :=
  map_ext F (plane_dual h) h ((block_dual ..).trans he)

lemma map_det {A : Endo} (h : PlaneMap x A) : Screen.det x A = (block U A).det := by
  rw [← det_block F, plane_tangentPart h]

end Block

end Horizon

end

end NullPenrose.ShearedFit
