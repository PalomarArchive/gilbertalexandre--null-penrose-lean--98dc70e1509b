module

public import NullPenrose.Characteristic.SpinKoszul

/-!
# Normal extensions of tetrad vectors on the sphere

A fixed ambient vector is projected at each point. The resulting vector
fields have zero background covariant derivative at their centre. Their
Lie bracket there vanishes. The second derivative of the projections
accounts for the positive curvature of the round sphere.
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

def axis (z a : Base) (t : ℝ) : Base := z + t • a

lemma axis_zero (z a : Base) : axis z a 0 = z := by simp [axis]

lemma axis_deriv (z a : Base) : HasDerivAt (axis z a) a 0 :=
  (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add z).congr_deriv (one_smul ℝ a)

lemma along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Base → F} (hf : ContDiff ℝ 1 f) (z a : Base) :
    HasDerivAt (fun t => f (axis z a t)) (fderiv ℝ f z a) 0 :=
  (hf.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (axis_deriv z a) (axis_zero z a).symm

lemma along_unique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Base → F} (hf : ContDiff ℝ 1 f) {z a : Base} {v : F}
    (h : HasDerivAt (fun t => f (axis z a t)) v 0) : fderiv ℝ f z a = v :=
  (along hf z a).unique h

def field (v : Spin) (z : Base) : Spin := proj z.2 v

lemma field_C2 (v : Spin) : ContDiff ℝ 2 (field v) :=
  contDiff_const.prodMk (contDiff_const.prodMk (contDiff_tproj contDiff_snd contDiff_const))

lemma field_C1 (v : Spin) : ContDiff ℝ 1 (field v) := (field_C2 v).of_le (by norm_num)

lemma field_eq {z : Base} {v : Spin} (hv : Tan z.2 v) : field v z = v := Collar.proj_eq hv

lemma field_diff (z a : Base) (v : Spin) :
    fderiv ℝ (field v) z a =
      horizontal (-(v.2.2 ⬝ᵥ a.2) • z.2 - (v.2.2 ⬝ᵥ z.2) • a.2) := by
  have hx := (axis_deriv z a).snd
  have hv := hasDerivAt_const (0:ℝ) v.2.2
  have h := hv.sub ((hasDerivAt_dot hv hx).smul hx)
  apply along_unique (field_C1 v)
  refine ((hasDerivAt_const (0:ℝ) v.1).prodMk
    ((hasDerivAt_const (0:ℝ) v.2.1).prodMk h)).congr_deriv ?_
  rw [axis_zero, zero_dotProduct, zero_add, zero_sub, horizontal]
  congr 2
  module

lemma field_normal {z : Base} {v : Spin} (hv : Tan z.2 v) (a : Base) :
    fderiv ℝ (field v) z a = -(v.2.2 ⬝ᵥ a.2) • horizontal z.2 := by
  change v.2.2 ⬝ᵥ z.2 = 0 at hv
  simp [field_diff, hv, horizontal]

def direction (a : Event) (z : Base) : Base := foot (field a z)
lemma direction_C1 (a : Event) : ContDiff ℝ 1 (direction a) :=
  (foot_C2.of_le (by norm_num)).comp (field_C1 a)

lemma direction_diff {z : Base} {a : Event} (ha : Tan z.2 a) (u : Base) :
    fderiv ℝ (direction a) z u = (0, -(a.2.2 ⬝ᵥ u.2) • z.2) := by
  have h := along (field_C1 a) z u
  rw [field_normal ha] at h
  apply along_unique (direction_C1 a)
  exact (HasDerivAt.prodMk h.fst h.snd.snd).congr_deriv (by simp [horizontal])

lemma brackets {z : Base} {a b : Event} (ha : Tan z.2 a) (hb : Tan z.2 b) :
    fderiv ℝ (direction b) z (direction a z) -
    fderiv ℝ (direction a) z (direction b z) = 0 := by
  rw [direction_diff ha, direction_diff hb, direction, direction, field_eq ha, field_eq hb]
  simp [foot, dotProduct_comm]

def roundJet (b : Event) (v : Spin) (z : Base) : Spin :=
  proj z.2 (fderiv ℝ (field v) z (direction b z))

lemma roundJet_eq (b : Event) (v : Spin) (z : Base) :
    roundJet b v z =
      horizontal (-((v.2.2 ⬝ᵥ (direction b z).2) • tproj z.2 z.2) -
        (v.2.2 ⬝ᵥ z.2) • tproj z.2 (direction b z).2) := by
  simp only [roundJet, field_diff, proj, horizontal, ← tangentMap_apply, map_sub, map_smul, neg_smul, map_neg]

lemma roundJet_C1 (b : Event) (v : Spin) : ContDiff ℝ 1 (roundJet b v) := by
  have h := ((field_C2 v).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
    (direction_C1 b)
  exact h.fst.prodMk (h.snd.fst.prodMk (contDiff_tproj contDiff_snd h.snd.snd))

lemma roundJet_zero {z : Base} (hx : z.2 ∈ S2) {v : Spin} (hv : Tan z.2 v) (b : Event) :
    roundJet b v z = 0 := by
  change v.2.2 ⬝ᵥ z.2 = 0 at hv
  simp [roundJet_eq, hv, horizontal, tproj, show z.2 ⬝ᵥ z.2 = 1 from hx]

lemma proj_radial {z : Base} (hx : z.2 ∈ S2) {u : Base} (hu : u.2 ⬝ᵥ z.2 = 0) :
    HasDerivAt (fun t => tproj (axis z u t).2 (axis z u t).2) 0 0 := by
  have h := (axis_deriv z u).snd
  refine (HasDerivAt.sub h ((hasDerivAt_dot h h).smul h)).congr_deriv ?_
  simp [axis_zero, hu, dotProduct_comm z.2 u.2, show z.2 ⬝ᵥ z.2 = 1 from hx]

lemma roundJet_diff {z : Base} (hx : z.2 ∈ S2) {a b : Event} {v : Spin}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hv : Tan z.2 v) :
    fderiv ℝ (roundJet b v) z (foot a) = horizontal (-(v.2.2 ⬝ᵥ a.2.2) • b.2.2) := by
  have hc := hasDerivAt_const (0:ℝ) v.2.2
  have h₁ := (hasDerivAt_dot hc (along (direction_C1 b) z (foot a)).snd).smul
    (proj_radial (u := foot a) hx ha)
  have hpt : ContDiff ℝ 1 (fun y => tproj y.2 (direction b y).2) :=
    contDiff_tproj contDiff_snd (direction_C1 b).snd
  have h₂ := (hasDerivAt_dot hc (axis_deriv z (foot a)).snd).smul (along hpt z (foot a))
  apply along_unique (roundJet_C1 b v)
  have h := (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (h₁.neg.sub h₂))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall (fun _ => roundJet_eq ..))).congr_deriv ?_
  have ht : tproj z.2 z.2 = 0 := by simp [tproj, show z.2 ⬝ᵥ z.2 = 1 from hx]
  have htb : tproj z.2 b.2.2 = b.2.2 := Screen.proj_eq hb
  have hd : direction b z = foot b := congrArg foot (field_eq hb)
  change v.2.2 ⬝ᵥ z.2 = 0 at hv
  simp [axis_zero, ht, hv, hd, horizontal, foot, htb]

end Horizon

end

end NullPenrose.ShearedFit
