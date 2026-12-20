module

public import NullPenrose.Characteristic.SpinTransport

/-!
# Curvature of the sheared metric by commutation

The two differentiation directions are tangent to the physical sheet.
They may have nonzero components in the affine direction. The third
argument may also point transversely. Consequently the contractions in
the null constraints are determined by the connection already computed.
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

lemma spin_dir_add (z : Base) (a b : Event) (v : Spin) :
    D.spin z (a + b) v = D.spin z a v + D.spin z b v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [spin, h, G, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add,
      add_smul, map_add]
    ring
  · simp only [spin, h, F, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add,
      sub_dotProduct, add_smul, map_add]
    ring
  · simp only [spin, F, G, eta, Prod.fst_add, Prod.snd_add, map_add, add_smul, dotProduct_add]
    module

lemma spin_dir_smul (z : Base) (r : ℝ) (a : Event) (v : Spin) :
    D.spin z (r • a) v = r • D.spin z a v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [spin, h, G, Prod.smul_fst, Prod.smul_snd, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, map_smul]
    ring
  · simp only [spin, h, F, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      sub_dotProduct, smul_eq_mul, map_smul]
    ring
  · simp only [spin, F, G, eta, Prod.smul_fst, Prod.smul_snd, map_smul,
      dotProduct_smul, smul_eq_mul]
    module

def coefficients (z : Base) : Event →L[ℝ] Spin →L[ℝ] Spin :=
  LinearMap.toContinuousLinearMap {
    toFun := D.generator z
    map_add' := fun a b => ContinuousLinearMap.ext (D.spin_dir_add z a b)
    map_smul' := fun r a => ContinuousLinearMap.ext (D.spin_dir_smul z r a)
  }

lemma coefficients_C1 : ContDiff ℝ 1 D.coefficients :=
  contDiff_clm_apply_iff.mpr D.generator_C1

lemma normal_spin {z : Base} (hx : z.2 ∈ S2) (v : Spin) :
    D.spin z (horizontal z.2) v = 0 := by
  simp [spin, F, G, eta, h, horizontal, D.twist_tan hx, (D.V_plane hx).normal,
    (D.frameE_plane hx).normal, turn_tan]

def change (b : Event) (v : Spin) (z : Base) := D.spin z (field b z) (field v z)

lemma change_C1 (b : Event) (v : Spin) : ContDiff ℝ 1 (D.change b v) :=
  (D.coefficients_C1.clm_apply (field_C1 b)).clm_apply (field_C1 v)

def spinJet (z : Base) (a b : Event) (v : Spin) :=
  fderiv ℝ (fun y => D.spin y b v) z (foot a)

lemma spinJet_eq (z : Base) (a b : Event) (v : Spin) :
    D.spinJet z a b v = fderiv ℝ D.coefficients z (foot a) b v := by
  have h := ((along D.coefficients_C1 z (foot a)).clm_apply
    (hasDerivAt_const (0:ℝ) b)).clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [map_zero, add_zero] at h
  exact along_unique (D.spin_C1 b v) h

lemma change_diff {z : Base} (hx : z.2 ∈ S2) (a : Event) {b : Event} {v : Spin}
    (hb : Tan z.2 b) (hv : Tan z.2 v) :
    fderiv ℝ (D.change b v) z (foot a) = D.spinJet z a b v := by
  have h := ((along D.coefficients_C1 z (foot a)).clm_apply
    (along (field_C1 b) z (foot a))).clm_apply (along (field_C1 v) z (foot a))
  rw [D.spinJet_eq]
  apply along_unique (D.change_C1 b v)
  refine h.congr_deriv ?_
  rw [axis_zero, field_eq hb, field_eq hv, field_normal hb, field_normal hv, add_apply]
  change _ + D.spin z (_ • horizontal z.2) v + D.spin z b (_ • horizontal z.2) = _
  rw [D.spin_dir_smul, D.normal_spin hx, D.spin_smul, D.spin_normal hx,
    smul_zero, smul_zero, add_zero, add_zero]

def cov (a : Event) (Y : Base → Spin) (z : Base) : Spin :=
  proj z.2 (fderiv ℝ Y z (direction a z)) + D.spin z (field a z) (Y z)

lemma cov_field (a : Event) (v : Spin) :
    D.cov a (field v) = roundJet a v + D.change a v := rfl

lemma cov_field_C1 (a : Event) (v : Spin) : ContDiff ℝ 1 (D.cov a (field v)) :=
  (roundJet_C1 a v).add (D.change_C1 a v)

lemma cov_field_eq {z : Base} (hx : z.2 ∈ S2) {b : Event} {v : Spin}
    (hb : Tan z.2 b) (hv : Tan z.2 v) :
    D.cov b (field v) z = D.spin z b v := by
  rw [D.cov_field, Pi.add_apply, roundJet_zero hx hv, zero_add, change, field_eq hb, field_eq hv]

lemma cov2 {z : Base} (hx : z.2 ∈ S2) {a b : Event} {v : Spin}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hv : Tan z.2 v) :
    D.cov a (D.cov b (field v)) z =
      horizontal (-(v.2.2 ⬝ᵥ a.2.2) • b.2.2) +
      proj z.2 (D.spinJet z a b v) + D.spin z a (D.spin z b v) := by
  rw [cov, D.cov_field_eq hx hb hv, direction, field_eq ha, D.cov_field,
    fderiv_add ((roundJet_C1 b v).differentiable one_ne_zero z)
      ((D.change_C1 b v).differentiable one_ne_zero z),
    add_apply, D.change_diff hx _ hb hv, roundJet_diff hx ha hb hv]
  have he : ∀ q : Spin, proj z.2 (horizontal (-(v.2.2 ⬝ᵥ a.2.2) • b.2.2) + q) =
      horizontal (-(v.2.2 ⬝ᵥ a.2.2) • b.2.2) + proj z.2 q := by
    intro q
    have hbt : tangentMap z.2 b.2.2 = b.2.2 :=
      (tangentMap_apply _ _).trans (Screen.proj_eq hb)
    simp only [proj, horizontal, Prod.fst_add, Prod.snd_add, ← tangentMap_apply, map_add,
      map_smul, hbt, Prod.mk_add_mk]
  rw [he]

/-- Tangential Riemann curvature in the lifted frame. The first two
arguments are restricted to the sheet. The bracket of the chosen
extensions vanishes at the centre by `Horizon.brackets`. -/
def curvature (z : Base) (a b : Event) (v : Spin) : Spin :=
  D.cov (atH (foot a)) (D.cov (atH (foot b)) (field v)) z -
    D.cov (atH (foot b)) (D.cov (atH (foot a)) (field v)) z

theorem commutator {z : Base} (hx : z.2 ∈ S2) {a b : Event} {v : Spin}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hv : Tan z.2 v)
    (ha₀ : a.2.1 = 0) (hb₀ : b.2.1 = 0) :
    D.curvature z a b v =
      horizontal ((v.2.2 ⬝ᵥ b.2.2) • a.2.2 - (v.2.2 ⬝ᵥ a.2.2) • b.2.2) +
      (proj z.2 (D.spinJet z a b v) - proj z.2 (D.spinJet z b a v)) +
      (D.spin z a (D.spin z b v) - D.spin z b (D.spin z a v)) := by
  rw [curvature, show atH (foot a) = a from by simp [atH, foot, ← ha₀],
    show atH (foot b) = b from by simp [atH, foot, ← hb₀],
    D.cov2 hx ha hb hv, D.cov2 hx hb ha hv]
  have he (u w : V3) : horizontal (u - w) = horizontal (-w) - horizontal (-u) := by
    simp [horizontal, sub_eq_add_neg, add_comm]
  rw [he, ← neg_smul, ← neg_smul]
  abel

lemma curvature_skew (z : Base) (a b : Event) (v : Spin) :
    D.curvature z a b v = -D.curvature z b a v := (neg_sub _ _).symm

end Data

end Horizon

end

end NullPenrose.ShearedFit
