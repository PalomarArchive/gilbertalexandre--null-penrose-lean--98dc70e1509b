module

public import NullPenrose.Characteristic.GaussianSection

/-!
# The moving tetrad

Koszul symbols in projected test fields differ from derivatives of
the lifted constant vectors by the change in the test vectors along
the sphere. This change produces the background curvature.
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

open Gaussian (horizon_diff atH_smooth)

lemma flat_C1 {U V : Base → Spin} (hu : ContDiff ℝ 1 U) (hv : ContDiff ℝ 1 V) :
    ContDiff ℝ 1 fun z => flat (U z) (V z) :=
  ((hu.fst.mul hv.snd.fst).add (hu.snd.fst.mul hv.fst)).neg.add
    (contDiff_dot hu.snd.snd hv.snd.snd)

lemma flat_diff {U V : Base → Spin} (hu : ContDiff ℝ 1 U) (hv : ContDiff ℝ 1 V) (z a : Base) :
    fderiv ℝ (fun y => flat (U y) (V y)) z a =
      flat (fderiv ℝ U z a) (V z) + flat (fderiv ℝ V z a) (U z) := by
  have h := along hu z a
  have k := along hv z a
  apply along_unique (flat_C1 hu hv)
  refine ((((HasDerivAt.mul h.fst k.snd.fst).add (HasDerivAt.mul h.snd.fst k.fst)).neg).add
    (hasDerivAt_dot h.snd.snd k.snd.snd)).congr_deriv ?_
  rw [axis_zero, dotProduct_comm (U z).2.2, Collar.Fields.flat, Collar.Fields.flat]
  ring

namespace Data

variable (D : Data)

lemma cov_flat {U V : Base → Spin} (hu : ContDiff ℝ 1 U) (hv : ContDiff ℝ 1 V)
    {z : Base} {a : Event} (ha : Tan z.2 a) (htu : Tan z.2 (U z)) (htv : Tan z.2 (V z)) :
    fderiv ℝ (fun y => flat (U y) (V y)) z (foot a) =
      flat (D.cov a U z) (V z) + flat (D.cov a V z) (U z) := by
  rw [flat_diff hu hv, cov, cov, direction, field_eq ha, flat_add, flat_add,
    flat_proj htv, flat_proj htu]
  linarith only [D.spin_skew z a (U z) (V z)]

def sectionV (a : Event) (z : Base) := D.lift (atH z) a

lemma section_C2 (a : Event) : ContDiff ℝ 2 (D.sectionV a) :=
  (D.lift_C2 a).comp atH_smooth

lemma section_C1 (a : Event) : ContDiff ℝ 1 (D.sectionV a) := (D.section_C2 a).of_le (by norm_num)

lemma section_tangent (a : Event) : Tangent (D.sectionV a) :=
  fun z hx => D.lift_tan (y := atH z) hx a

lemma section_proj {z : Base} (hx : z.2 ∈ S2) (a : Event) :
    D.sectionV (field a z) z = D.sectionV a z := by
  rw [sectionV, sectionV, D.lift_origin, D.lift_origin, field, proj, plane_self (D.frameE_plane hx)]

lemma section_diff (z : Base) (b c : Event) (hb₀ : b.2.1 = 0) :
    fderiv ℝ (D.sectionV c) z (foot b) = D.liftJet z b c := by
  have hu := horizon_diff ((D.lift_C2 c).of_le (by norm_num)) z (foot b)
  rw [Gaussian.atH_foot hb₀, D.lift_diff] at hu
  exact hu

lemma cov_section (z : Base) {b : Event} (hb : Tan z.2 b) (hb₀ : b.2.1 = 0) (c : Event) :
    D.cov b (D.sectionV c) z = D.connection z b c := by
  rw [cov, direction, field_eq hb, D.section_diff _ _ _ hb₀]
  rfl

lemma frame_normal_deriv {z : Base} (hz : D.Tube z) {a : Base} (ha : a.2 ⬝ᵥ z.2 = 0) :
    fderiv ℝ D.frameE z a z.2 = - D.frameE z a.2 := by
  have he := D.frameE_C2.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have hf : ContDiff ℝ 1 (fun z : Base => D.frameE z z.2) := he.clm_apply contDiff_snd
  have hd := Gaussian.tube_diff hf (contDiff_const (c := (0:V3))) D.time.continuous D.hT
    (fun z hz => (D.frameE_plane (z := z) hz.1).normal) hz ha
  rw [along_unique hf ((along he z a).clm_apply (axis_deriv z a).snd),
    axis_zero, fderiv_const_apply] at hd
  exact eq_neg_of_add_eq_zero_left hd

lemma connection_proj {z : Base} (hz : D.Tube z) {b : Event} (hb₀ : b.2.1 = 0)
    (c : Event) :
    D.connection z (field b z) (field c z) =
      D.cov b (D.sectionV c) z + (c.2.2 ⬝ᵥ z.2) • D.sectionV (horizontal b.2.2) z := by
  have hb := field_tangent b z hz.1
  have he := D.frameE_plane (z := z) hz.1
  have h₀ : (field b z).2.1 = 0 := hb₀
  have h₁ : D.lift (atH z) (field c z) = D.lift (atH z) c := D.section_proj hz.1 c
  have h₂ := D.frame_normal_deriv hz (a := foot (field b z)) hb
  change fderiv ℝ D.frameE z _ _ = -D.frameE z (tproj z.2 b.2.2) at h₂
  rw [plane_self he] at h₂
  have h₃ : (field c z).2.2 = c.2.2 - (c.2.2 ⬝ᵥ z.2) • z.2 := rfl
  rw [connection, h₁, cov, direction, D.section_diff _ _ _ h₀]
  have hp : proj z.2 (D.liftJet z (field b z) (field c z)) =
      proj z.2 (D.liftJet z (field b z) c) +
        (c.2.2 ⬝ᵥ z.2) • D.sectionV (horizontal b.2.2) z := by
    have ht : tangentMap z.2 (D.frameE z b.2.2) = D.frameE z b.2.2 :=
      (tangentMap_apply _ _).trans (Screen.proj_eq (he.tangent _))
    simp only [liftJet,h₀,zero_smul,mul_zero,zero_mul,add_zero,h₃,map_sub,map_smul,h₂,
      smul_neg,sub_neg_eq_add,proj,horizontal,← tangentMap_apply,map_add,ht,
      sectionV,D.lift_origin,Prod.smul_mk,smul_zero,Prod.mk_add_mk]
  rw [hp, sectionV]
  unfold sectionV
  abel

end Data

end Horizon

end

end NullPenrose.ShearedFit
