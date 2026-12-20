module

public import NullPenrose.Characteristic.GaugePositive

/-!
# Recovering the complete normalized chart from the spacetime metric

A positive outgoing expansion in the original parameter determines
the terminal slope of the affine clock. The resulting data meet both
the geometric and the analytic hypotheses of the finite theorem.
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

def unitAt (x v : V3) := (S.R x)⁻¹ • S.angular x v

lemma unit_pair {x : V3} (hx : x ∈ S2) {u v : V3} (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
    G.M.g (S.point (S.T x,x)) (horizontal (S.unitAt x u)) (horizontal (S.unitAt x v)) =
      u ⬝ᵥ v := by
  have he : G.M.g (S.point (S.T x,x)) (horizontal (S.angular x u)) (horizontal (S.angular x v)) =
      S.R x ^ 2 * (u ⬝ᵥ v) := (S.q_pair ..).symm.trans (S.round hx hu hv)
  rw [unitAt,unitAt,horizontal_smul,horizontal_smul,map_smul,map_smul,smul_apply,
    smul_eq_mul,smul_eq_mul,he]
  have hr := S.R_pos x
  field_simp

lemma unit_tan {x v : V3} (hx : x ∈ S2) (hv : v ⬝ᵥ x = 0) :
    Tan (S.φ x) (horizontal (S.unitAt x v)) := by
  change S.unitAt x v ⬝ᵥ S.φ x = 0
  rw [unitAt,smul_dotProduct,S.angular_tan hx hv,smul_zero]

lemma unit_valid {x u v : V3} (F : Frame u v x) :
    (Tetrad.standard (horizontal (S.unitAt x u)) (horizontal (S.unitAt x v))).Valid G.M
      (atH (G.T (S.φ x),S.φ x)) := by
  have hx := S.sky F.hxx
  have hs := G.frame.basis (G.T (S.φ x),S.φ x) ⟨hx,(G.frame.pos _ hx).le,le_rfl⟩
  exact ⟨hx,ell_tan _,other_tan _,S.unit_tan F.hxx F.hux,S.unit_tan F.hxx F.hvx,
    (hs.hl ell).trans neg_zero,hs.hl other,
    (hs.hl (horizontal _)).trans neg_zero,(hs.hl (horizontal _)).trans neg_zero,
    (hs.hn other).trans neg_zero,
    (hs.hn (horizontal _)).trans neg_zero,(hs.hn (horizontal _)).trans neg_zero,
    (S.unit_pair F.hxx F.hux F.hux).trans F.hu,
    (S.unit_pair F.hxx F.hux F.hvx).trans F.huv,
    (S.unit_pair F.hxx F.hvx F.hvx).trans F.hv⟩

lemma rate_unit (x v : V3) :
    G.M.d (atH (G.T (S.φ x),S.φ x)) ell (horizontal (S.unitAt x v))
      (horizontal (S.unitAt x v)) = (S.R x)⁻¹ ^ 2 * (radial S.q (S.T x,x) v ⬝ᵥ v) := by
  rw [S.radial_q_pair,unitAt,horizontal_smul,Raw.d,map_smul,map_smul,smul_apply,
    smul_eq_mul,smul_eq_mul,pow_two,_root_.mul_assoc]
  rfl

lemma expanding (ω : ℝ × ℝ) :
    0 < Matrix.trace (skyBlock (radial S.q) ω (S.T (nVec ω.1 ω.2))) := by
  have F := axes_frame ω
  have h := G.expanding _ (S.sky F.hxx) _ _ (S.unit_valid F)
  rw [S.rate_unit,S.rate_unit,← mul_add] at h
  rw [Matrix.trace,Fin.sum_univ_two]
  exact pos_of_mul_pos_right h (sq_nonneg _)

def screenData : ScreenData where
  T := S.T
  R := S.R
  q := S.q
  κ := S.κ
  cut := S.T_C6.of_le (by norm_num)
  size := S.R_C5
  smooth := S.q_C5
  rateSmooth := S.radial_q.symm ▸ S.rate_C5
  inaffinity := S.κ_C5
  hT := S.T_pos
  hR := fun x _ => S.R_pos x
  symmetric := fun ω t _ => S.symmetric ω t
  det_pos := fun ω _ h => (S.positive ω h).1
  tr_pos := fun ω _ h => (S.positive ω h).2
  graph := S.graph
  expanding := S.expanding

def input : Input where
  M := G.M
  endTime := G.T
  φ := S.φ
  A := S.screenData
  regular := G.smooth.of_le (by norm_num)
  frame := G.frame
  label := S.smooth.of_le (by norm_num)
  sky := S.sky
  cut := fun _ _ => rfl
  accel := fun _ _ => rfl
  metric := fun z _ u v _ _ => (S.q_pair z u v).symm

def normalized := S.input.chart

theorem admissible {ν : ℝ} (hd : Dominant G.M G.T ν) (ht : Trapped G.M) :
    S.normalized.Admissible ν := S.input.admissible hd ht

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
