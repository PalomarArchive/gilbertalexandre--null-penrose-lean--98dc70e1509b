module

public import NullPenrose.Characteristic.ShearVector

/-!
# Null dominant energy under a change of sky

The scalar energy and mixed current are the two projections of a
single quadratic form. Its determinant is independent of the tilt,
including the degenerate case of zero null flux.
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

open Optics

namespace Tilt

def gram (M : M2) (v w : Plane) : ℝ := (P M v ⬝ᵥ P M w) / M.det ^ 2

lemma gram_sq (M : M2) (v : Plane) :
    NullConstraints.evF M v 0 ^ 2 + NullConstraints.evF M v 1 ^ 2 = gram M v v := by
  simp only [Turn.ev_eq, gram, dotProduct, Fin.sum_univ_two]
  ring

lemma gram_nonneg (M : M2) (v : Plane) : 0 ≤ gram M v v := by
  rw [← gram_sq]
  positivity

lemma gram_zero {M : M2} {v : Plane} (hm : M.det ≠ 0) (h : gram M v v = 0) :
    P M v = 0 :=
  dotProduct_self_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hm))

lemma gram_scale (M : M2) (v : Plane) {f : ℝ} (hf : 0 < f) (a : ℝ) :
    gram (f • Turn.matrix a M) (Turn.vec a v) (Turn.vec a v) = gram M v v / f ^ 2 := by
  have h := Turn.dominant a M v
  rw [gram_sq, gram_sq] at h
  rw [← h]
  unfold gram
  rw [P_scale, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Matrix.det_smul, Fintype.card_fin]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  field_simp

lemma project_dot {U : Fin 2 → V3} {x : V3} (h : Frame (U 0) (U 1) x)
    {v : V3} (hv : v ⬝ᵥ x = 0) (w : V3) :
    v ⬝ᵥ w = project U v ⬝ᵥ project U w := by
  rw [h.dot_eq, hv, zero_mul, add_zero]
  simp only [project, dotProduct, Fin.sum_univ_two]

lemma gram_project (S : Polar) (ω : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.X ω).T) (v w : V3) :
    S.hInv (s,nVec ω.1 ω.2) v ⬝ᵥ w / S.q (s,nVec ω.1 ω.2) =
      gram (E (S.X ω) s) (project (axes ω) v) (project (axes ω) w) := by
  rw [project_dot (axes_frame ω) (S.hInv_tan (nVec_dot_self _ _) _ _), S.hInv_project ω hs,
    S.q_det ω hs, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, smul_dotProduct,
    smul_eq_mul, dotProduct_comm _ (project _ w), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, adj_transpose, ← P_eq, ← P_eq, dotProduct_comm,
    gram]
  ring

def energy (X : ShearRay) (b : Plane) (s : ℝ) (J : Plane) (e : ℝ) : ℝ :=
  e - s * gram (E X s) J b + s ^ 2 * X.j s * gram (E X s) b b

lemma determinant (X : ShearRay) (b : Plane) (s : ℝ) (J : Plane) (e : ℝ) :
    4 * X.j s * energy X b s J e -
      gram (E X s) (current X b s J) (current X b s J) =
    4 * X.j s * e - gram (E X s) J J := by
  simp only [energy, gram, P_current, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (P _ b) (P _ J)]
  ring

theorem dominant {X : ShearRay} (s : ℝ) (hs : 0 ≤ s) (b J : Plane) (e : ℝ)
    (he : 0 ≤ e) (h : gram (E X s) J J ≤ 4 * X.j s * e) :
    0 ≤ energy X b s J e ∧
    gram (E X s) (current X b s J) (current X b s J) ≤ 4 * X.j s * energy X b s J e := by
  have hh := sub_nonneg.mpr h
  rw [← determinant X b s J e] at hh
  refine ⟨?_, sub_nonneg.mp hh⟩
  rcases (X.hj0 s).eq_or_lt with hz|hp
  · rw [← hz, mul_zero, zero_mul] at h
    have hj := gram_zero (det_E_pos X hs).ne' (h.antisymm (gram_nonneg _ _))
    simpa [energy, gram, hj, ← hz] using he
  · exact nonneg_of_mul_nonneg_right ((gram_nonneg _ _).trans (sub_nonneg.mp hh))
      (by positivity : 0 < 4 * X.j s)

lemma rescaled_dominant {X : ShearRay} {f : ℝ} (hf : 0 < f) (a s : ℝ) (hs : 0 ≤ s)
    (b J : Plane) (e : ℝ) (he : 0 ≤ e)
    (h : gram (E X (s/f)) J J ≤ 4 * X.j (s/f) * e) :
    let W := Turn.vec a (current X b (s/f) J)
    let Y := ray hf a X
    0 ≤ energy X b (s/f) J e ∧
      gram (E Y s) W W ≤ 4 * Y.j s * energy X b (s/f) J e := by
  have hd := dominant (s/f) (Dilation.nonneg hf hs) b J e he h
  dsimp only
  refine ⟨hd.1, ?_⟩
  rw [matrix, gram_scale _ _ hf]
  change _ ≤ 4 * (X.j (s/f) / f^2) * _
  convert div_le_div_of_nonneg_right hd.2 (sq_nonneg f) using 1
  ring

end Tilt

end

end NullPenrose.ShearedFit
