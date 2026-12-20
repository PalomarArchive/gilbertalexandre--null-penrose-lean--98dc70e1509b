module

public import NullPenrose.Characteristic.GaugeArea

/-!
# Terminal geometry in the given spacetime

All quantities here use the original spacetime metric and the final
two-surface. The outgoing null direction is normalized using the
unscaled trace of its second fundamental form on that surface.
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

namespace Gaussian

namespace Affine

namespace Sky

variable {G : Geometry} (S : Sky G)

def cut (x : V3) := S.point (S.T x,x)
def k := tgrad S.T
def V (x v : V3) : Event := (S.k x ⬝ᵥ v, 0, S.angular x v)

lemma cut_C6 : ContDiff ℝ 6 S.cut := S.point_C6.comp (S.T_C6.prodMk contDiff_id)
lemma k_C1 : ContDiff ℝ 1 S.k := contDiff_tgrad (S.T_C6.of_le (by norm_num))
lemma k_tan {x : V3} (hx : x ∈ S2) : S.k x ⬝ᵥ x = 0 := tgrad_tan S.T x hx

lemma V_C1 (v : V3) : ContDiff ℝ 1 (fun x => S.V x v) :=
  (contDiff_dot S.k_C1 contDiff_const).prodMk (contDiff_const.prodMk
    ((S.angular_C5.of_le (by norm_num)).clm_apply contDiff_const))

lemma V_tan {x v : V3} (hx : x ∈ S2) (hv : v ⬝ᵥ x = 0) :
    Tan (S.cut x).2.2 (S.V x v) := S.angular_tan hx hv

lemma cut_split {x : V3} (hx : x ∈ S2) : G.M.Split (S.cut x) := by
  have ht := S.sky hx
  exact G.frame.basis (G.T (S.φ x),S.φ x) ⟨ht,(G.frame.pos _ ht).le,le_rfl⟩

lemma induced {x u v : V3} (hx : x ∈ S2) (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
    G.M.g (S.cut x) (S.V x u) (S.V x v) = S.R x ^ 2 * (u ⬝ᵥ v) := by
  rw [pair_split (S.cut_split hx),show (S.V x u).2.1 = 0 from rfl,
    show (S.V x v).2.1 = 0 from rfl,mul_zero,zero_mul,add_zero,neg_zero,zero_add]
  exact (S.q_pair ..).symm.trans (S.round hx hu hv)

def slope (x : V3) := Screen.tr x (radial S.q (S.T x,x)) / (4 * S.R x)

lemma slope_C5 : ContDiff ℝ 5 S.slope := by
  unfold slope
  rw [S.radial_q]
  exact (Screen.tr_smooth contDiff_id (S.rate_C5.comp
    ((S.T_C6.of_le (by norm_num)).prodMk contDiff_id))).div
    (contDiff_const.mul S.R_C5) (fun x => (mul_pos (by norm_num) (S.R_pos x)).ne')

lemma slope_eq {x : V3} (hx : x ∈ S2) : S.slope x = S.screenData.slope x := by
  rw [ScreenData.slope,S.screenData.radius_exists.choose_spec.2.2 _ hx]
  rfl

lemma slope_pos {x : V3} (hx : x ∈ S2) : 0 < S.slope x :=
  (S.slope_eq hx).symm ▸ S.screenData.slope_pos x hx

lemma lapse_exists : ∃ f : V3 → ℝ, ContDiff ℝ 5 f ∧ (∀ x, 0 < f x) ∧
    ∀ x ∈ S2, f x = (S.slope x)⁻¹ := by
  obtain ⟨f,hf,hp,he⟩ := positive_near isCompact_S2 ⟨_,nVec_dot_self 0 0⟩
    S.slope_C5 (fun _ h => S.slope_pos h)
  exact ⟨fun x => (f x)⁻¹,hf.inv (fun x => (hp x).ne'),fun x => inv_pos.mpr (hp x),
    fun x hx => congrArg Inv.inv (he x hx).self_of_nhds⟩

def lapse := S.lapse_exists.choose

lemma lapse_C5 : ContDiff ℝ 5 S.lapse := S.lapse_exists.choose_spec.1

lemma lapse_pos (x : V3) : 0 < S.lapse x := S.lapse_exists.choose_spec.2.1 x

lemma lapse_eq {x : V3} (hx : x ∈ S2) : S.lapse x = (S.slope x)⁻¹ :=
  S.lapse_exists.choose_spec.2.2 _ hx

lemma lapse_clock {x : V3} (hx : x ∈ S2) :
    S.lapse x = S.input.α (S.normalized.S.T x,x) := by
  rw [S.lapse_eq hx,S.slope_eq hx]
  exact (S.screenData.clock.final_scale hx).symm

def outgoing (x : V3) := S.lapse x • ell
def unscaled (x : V3) : Event :=
  ((S.k x ⬝ᵥ S.k x) / (2 * S.R x ^ 2),1,S.angular x ((1 / S.R x ^ 2) • S.k x))
def normal (x : V3) := (S.lapse x)⁻¹ • S.unscaled x

lemma unscaled_C1 : ContDiff ℝ 1 S.unscaled := by
  have hr := (S.R_C5.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 5)).pow 2
  have hp (x : V3) : 0 < S.R x ^ 2 := sq_pos_of_pos (S.R_pos x)
  exact ((contDiff_dot S.k_C1 S.k_C1).div (contDiff_const.mul hr)
    (fun x => (mul_pos (by norm_num) (hp x)).ne')).prodMk
    (contDiff_const.prodMk ((S.angular_C5.of_le (by norm_num)).clm_apply
      ((contDiff_const.div hr (fun x => (hp x).ne')).smul S.k_C1)))

lemma normal_C1 : ContDiff ℝ 1 S.normal :=
  ((S.lapse_C5.of_le (by norm_num)).inv fun x => (S.lapse_pos x).ne').smul S.unscaled_C1

variable {x : V3} (hx : x ∈ S2)
include hx

lemma angular_shift_tan : (1 / S.R x ^ 2) • S.k x ⬝ᵥ x = 0 := by
  rw [smul_dotProduct,S.k_tan hx,smul_zero]

lemma normal_tan : Tan (S.cut x).2.2 (S.normal x) := by
  have hh : (S.unscaled x).2.2 ⬝ᵥ (S.cut x).2.2 = 0 :=
    S.angular_tan hx (S.angular_shift_tan hx)
  unfold Tan
  rw [normal,Prod.smul_snd,Prod.smul_snd,smul_dotProduct,hh,smul_zero]

lemma normal_null : G.M.g (S.cut x) (S.normal x) (S.normal x) = 0 := by
  have hh : G.M.Q (S.cut x) (S.unscaled x) (S.unscaled x) =
      S.R x ^ 2 * ((1 / S.R x ^ 2) • S.k x ⬝ᵥ (1 / S.R x ^ 2) • S.k x) :=
    (S.q_pair ..).symm.trans (S.round hx (S.angular_shift_tan hx) (S.angular_shift_tan hx))
  have he : G.M.g (S.cut x) (S.unscaled x) (S.unscaled x) = 0 := by
    rw [pair_split (S.cut_split hx),hh,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    simp only [unscaled]
    field_simp [(S.R_pos x).ne']
    ring
  simp [normal,he]

lemma normal_pair : G.M.g (S.cut x) (S.normal x) (S.outgoing x) = -1 := by
  rw [G.M.symm,outgoing,map_smul,smul_apply,(S.cut_split hx).hl]
  simp [normal,unscaled,(S.lapse_pos x).ne']

lemma normal_ell : G.M.g (S.cut x) ell (S.normal x) = -(S.lapse x)⁻¹ := by
  rw [(S.cut_split hx).hl]
  simp [normal,unscaled]

lemma normal_orthogonal {u : V3} (hu : u ⬝ᵥ x = 0) :
    G.M.g (S.cut x) (S.normal x) (S.V x u) = 0 := by
  have hh : G.M.Q (S.cut x) (S.unscaled x) (S.V x u) =
      S.R x ^ 2 * ((1 / S.R x ^ 2) • S.k x ⬝ᵥ u) :=
    (S.q_pair ..).symm.trans (S.round hx (S.angular_shift_tan hx) hu)
  rw [normal,map_smul,smul_apply,pair_split (S.cut_split hx),hh,smul_dotProduct,smul_eq_mul]
  apply mul_eq_zero_of_right
  rw [smul_eq_mul]
  simp only [unscaled,V,mul_zero,zero_add,one_mul]
  field_simp [(S.R_pos x).ne']
  ring

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
