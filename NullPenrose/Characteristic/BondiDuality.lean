module

public import NullPenrose.Characteristic.BondiTilt

/-!
# The duality equations in the parallel coframe

The cofactor acting on the projected dual radiation rotates the undualized
cofactor by ninety degrees. The determinant in this formula is fixed by the
luminosity condition.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity

namespace Light

variable (O : Observer) (ω : RN.Angle)

def screen (v : V3) := factor O (sourceAt O ω) • Momentum.project (frameAt O ω) v

lemma screen_sub (v w : V3) :
    screen O ω (v-w) = screen O ω v - screen O ω w := by
  rw [screen,screen,screen,project_sub,smul_sub]

lemma screen_smul (r : ℝ) (v : V3) : screen O ω (r • v) = r • screen O ω v := by
  rw [screen,screen,project_smul,smul_comm]

lemma turn {M : M2} (hd : M.det ≠ 0) {v w u : Plane} (he : v = ![-u 1,u 0])
    (hu : u = ((1/M.det) • adj (Mᵀ*M)) *ᵥ w) :
    Momentum.P M v = ![-Momentum.P M w 1,Momentum.P M w 0] := by
  rw [he,hu]
  ext i
  fin_cases i <;> simp only [Momentum.P,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp [adj,Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

variable {O} {D : Gauge} {S : Expansion} {T : Radiation} (H : Rays O D S T)
variable {v w : V3} {s : ℝ}

include H

lemma cofactor_inverse (hs : 0 ≤ s) :
    let M := (H.ray ω).M s
    let B := D.cometric O S s (pt (sourceAt O ω))
    (1/M.det) • adj (Mᵀ*M) = block (frameAt O ω) B := by
  have h := H.normalized hs (sourceAt O ω)
  have hB := reciprocal_matrix (frameAt_frame O ω) h
  rw [inverse,h.block_det (frameAt_frame O ω),inv_one,one_smul] at hB
  dsimp only
  rw [H.ray_gram ω hs,H.ray_matrix,H.determinant ω hs,Transport.metric,adj_dilation,
    smul_smul,one_div,inv_mul_cancel₀ (sq_pos_of_pos (distance_pos O D ω hs)).ne',one_smul]
  exact hB.symm

lemma star (hs : 0 ≤ s) (hw : w ⬝ᵥ pt (sourceAt O ω) = 0)
    (he : crossProduct v (pt (sourceAt O ω)) =
      D.cometric O S s (pt (sourceAt O ω)) w) :
    let M := (H.ray ω).M s
    Momentum.P M (screen O ω v) = ![-Momentum.P M (screen O ω w) 1,Momentum.P M (screen O ω w) 0] := by
  let B := D.cometric O S s (pt (sourceAt O ω))
  have hF := frameAt_frame O ω
  have hp : screen O ω v = ![-screen O ω (B w) 1,screen O ω (B w) 0] := by
    ext i
    dsimp only [screen,Pi.smul_apply,Momentum.project,B]
    rw [← he,← cross_anticomm]
    simp only [neg_dotProduct,turn_left hF,turn_right hF]
    fin_cases i <;> simp
  dsimp only
  refine turn (M := (H.ray ω).M s) (w := screen O ω w) (by rw [H.ray_matrix]; exact (H.positive ω hs).ne') hp ?_
  rw [cofactor_inverse ω H hs,screen,screen,Matrix.mulVec_smul,block_apply hF _ hw]

lemma square (hs : 0 ≤ s) (hv : v ⬝ᵥ pt (sourceAt O ω) = 0) :
    let M := (H.ray ω).M s
    RN.sq (Momentum.P M (screen O ω v)) / M.det^2 =
      focus (D.cometric O S s (pt (sourceAt O ω))) (radius O D ω s) v := by
  have hd := distance_pos O D ω hs
  have hf := factor_positive O (sourceAt O ω)
  dsimp only [screen,focus]
  rw [H.projected_square ω hs hv,H.ray_matrix,H.determinant ω hs,radius_eq]
  field_simp

omit H in
lemma residual {M : M2} (hd : M.det ≠ 0) (v w J : V3) (p b : ℝ)
    (he : Momentum.P M (screen O ω v) = ![-Momentum.P M (screen O ω w) 1,Momentum.P M (screen O ω w) 0]) :
    Maxwell.residual M (screen O ω v) (screen O ω J) p b =
      Momentum.P M (screen O ω (J - momentum p b v w)) := by
  have hsub (a b : Plane) : Momentum.P M (a-b) = Momentum.P M a - Momentum.P M b := by simp only [Momentum.P_eq,mulVec_sub]
  have hsm (c : ℝ) (u : Plane) : Momentum.P M (c • u) = c • Momentum.P M u := by simp only [Momentum.P_eq,mulVec_smul]
  simp only [Maxwell.residual,momentum,epsilon,screen_sub,screen_smul,hsub,hsm,he]
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [Maxwell.momentum] <;> field_simp

set_option maxHeartbeats 600000 in
lemma dominant (hs : 0 ≤ s) {J : V3} {p b j e : ℝ}
    (hv : v ⬝ᵥ pt (sourceAt O ω) = 0)
    (hw : w ⬝ᵥ pt (sourceAt O ω) = 0)
    (he : crossProduct v (pt (sourceAt O ω)) =
      D.cometric O S s (pt (sourceAt O ω)) w)
    (hd : let B := D.cometric O S s (pt (sourceAt O ω))
          let r := radius O D ω s
          Matter.Cone B r (j - focus B r v) (e - (p^2 + b^2)) (J - momentum p b v w) ∧
          (J - momentum p b v w) ⬝ᵥ pt (sourceAt O ω) = 0) :
    Maxwell.Dominant ((H.ray ω).M s) (screen O ω v) (screen O ω J) j e p b := by
  let M := (H.ray ω).M s
  have hM : 0 < M.det := by dsimp only [M]; rw [H.ray_matrix]; exact H.positive ω hs
  have hn : Complex.normSq (epsilon M (screen O ω v)) =
      focus (D.cometric O S s (pt (sourceAt O ω))) (radius O D ω s) v := by
    rw [← square ω H hs hv]
    change Complex.normSq (epsilon M _) = RN.sq _ / M.det ^ 2
    simp only [epsilon,Complex.normSq_apply,RN.sq]
    field_simp
    ring
  refine ⟨by rw [show (H.ray ω).M s = M from rfl,hn]; exact hd.1.pos,
    hd.1.incoming_nonneg,?_⟩
  change RN.sq (Maxwell.residual M _ _ _ _) ≤ _ * (j - Complex.normSq (epsilon M _)) * _
  rw [hn,residual ω hM.ne' v w J p b (star ω H hs hw he)]
  have hh := hd.1.cone
  have hr := radius_pos O D ω hs
  have hf := square ω H hs hd.2
  dsimp only at hf
  rw [focus,div_eq_div_iff (sq_pos_of_pos hM).ne' (sq_pos_of_pos hr).ne'] at hf
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  rw [show M = (H.ray ω).M s from rfl,hf]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by ring)

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
