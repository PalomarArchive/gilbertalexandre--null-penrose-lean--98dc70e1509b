module

public import NullPenrose.ShearedComplete.MetricInvariant

/-!
# Optical consequences of saturation on individual generators

Equality of initial area density and squared delay is independent of
the affine normalization. Rigidity holds on every closed segment, with
no assumption that the delays on different generators coincide.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


lemma covector_zero {M : M2} (hm : M.det ≠ 0) {w : Plane}
    (h : NullConstraints.evF M w 0 ^ 2 + NullConstraints.evF M w 1 ^ 2 ≤ 0) : w = 0 := by
  have he : (inverse M)ᵀ *ᵥ w = 0 := by
    ext i
    rw [Matrix.mulVec_transpose,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
      Parallel.inverse_entry,Parallel.inverse_entry]
    change NullConstraints.evF M w i = 0
    fin_cases i
    · exact sq_eq_zero_iff.mp (le_antisymm
        (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h) (sq_nonneg _))
    · exact sq_eq_zero_iff.mp (le_antisymm
        (le_trans (le_add_of_nonneg_left (sq_nonneg _)) h) (sq_nonneg _))
  have hh := congrArg (fun v => Mᵀ *ᵥ v) he
  simpa only [Matrix.mulVec_mulVec,← Matrix.transpose_mul,inverse_left _ hm,
    Matrix.transpose_one,Matrix.one_mulVec, Matrix.mulVec_zero] using hh

namespace Physical

def Saturated (S : Physical) : Prop := ∀ x ∈ S2, S.q (0,x) = S.u x ^ 2

namespace Saturated

variable {S : Physical} (h : S.Saturated) (ω : ℝ × ℝ) {s : ℝ}
include h

lemma initial : (S.X ω).r 0 = (S.X ω).u := by
  have he := (S.q_eq ω ⟨le_rfl,(S.X ω).hT.le⟩).symm.trans (h _ (nVec_dot_self _ _))
  rw [S.radius]
  exact (sq_eq_sq₀ ((S.X ω).r_pos le_rfl).le (S.upos _ (nVec_dot_self _ _)).le).mp he

lemma radius (hs : 0 ≤ s) : (S.X ω).r s = s + S.u (nVec ω.1 ω.2) :=
  (Optical.radius (h.initial ω) hs).trans (congrArg (s + ·) (S.radius ω))

lemma coframe (hs : 0 ≤ s) :
    E (S.X ω) s = (s + S.u (nVec ω.1 ω.2)) • (1 : M2) := by
  rw [E, Optical.conformal (h.initial ω) hs, Optical.anticonformal (h.initial ω) hs,
    S.radius]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

lemma velocity (hs : 0 ≤ s) : E₁ (S.X ω) s = 1 := by
  rw [E₁, Optical.conformal_first (h.initial ω) hs,
    Optical.anticonformal_first (h.initial ω) hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

lemma density (hs : 0 ≤ s) : (S.X ω).j s = 0 := Optical.density (h.initial ω) hs

lemma area (hs : s ∈ Icc 0 (S.X ω).T) :
    S.q (s,nVec ω.1 ω.2) = (s+S.u (nVec ω.1 ω.2)) ^ 2 := by
  rw [S.q_eq ω hs,h.radius ω hs.1]

lemma shape (hs : s ∈ Icc 0 (S.X ω).T) :
    block (axes ω) (S.B (s,nVec ω.1 ω.2)) = (1/(s+S.u (nVec ω.1 ω.2))) • (1 : M2) := by
  have hp := add_pos_of_nonneg_of_pos hs.1 (S.upos _ (nVec_dot_self ω.1 ω.2))
  rw [S.block_B ω hs,h.coframe ω hs.1,h.velocity ω hs.1,Matrix.mul_one,inverse_scalar _ hp.ne']

lemma current (hs : s ∈ Icc 0 (S.X ω).T) : components S.Jm ω s = 0 := by
  apply covector_zero (det_E_pos (S.X ω) hs.1).ne'
  have hi := (S.cone ω s hs).2
  rw [h.density ω hs.1, mul_zero, zero_mul] at hi
  exact hi

lemma representative (hs : s ∈ Icc 0 (S.X ω).T) : S.J (s,nVec ω.1 ω.2) = 0 := by
  have hi := (S.current_cone ω s hs).2
  rw [h.density ω hs.1,mul_zero,zero_mul] at hi
  have hp := covector_zero (det_E_pos (S.X ω) hs.1).ne' hi
  apply tangent_ext (axes_frame ω) (S.J_tan (nVec_dot_self _ _) _) (zero_dotProduct _)
  exact hp.trans (by ext i; simp [project])

lemma shape_dual {x b : V3} (hx : x ∈ S2) (hb : b ⬝ᵥ x = 0) (hs : s ∈ Icc 0 (S.T x)) :
    tproj x (dual (S.B (s,x)) b) = (1/(s+S.u x)) • b := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have hh : s ∈ Icc 0 (S.X (θ,φ)).T := by rw [S.graph]; exact hs
  refine tangent_ext (axes_frame (θ,φ)) (tproj_tangent hx _) ?_ ?_
  · rw [smul_dotProduct,hb,smul_zero]
  · rw [project_tangent (axes_frame (θ,φ)),block_apply (axes_frame (θ,φ)) _ hb,
      block_dual,h.shape (θ,φ) hh,Matrix.transpose_smul,Matrix.transpose_one,
      Matrix.smul_mulVec,Matrix.one_mulVec,project_smul]

lemma shiftW_zero {x : V3} (hx : x ∈ S2) (hs : s ∈ Icc 0 (S.T x)) (O : Observer) :
    tproj x (S.shiftW O.b (s,x)) = 0 ↔
      tproj x (S.W s x) = (S.u x / (s+S.u x)) • O.b x := by
  have hr := add_pos_of_nonneg_of_pos hs.1 (S.upos _ hx)
  have he := h.shape_dual hx (O.btan hx) hs
  have hb : tproj x (O.b x) = O.b x := by simp [tproj,O.btan hx]
  dsimp only [Physical.shiftW]
  rw [← tangentMap_apply,map_sub,map_add,map_smul,tangentMap_apply,tangentMap_apply,
    tangentMap_apply,he,hb,smul_smul,sub_eq_zero,← eq_sub_iff_add_eq]
  have hi : O.b x - (s * (1 / (s + S.u x))) • O.b x =
      (S.u x / (s + S.u x)) • O.b x := by
    rw [← one_smul ℝ (O.b x),smul_smul,smul_smul,← sub_smul]
    congr 1
    field_simp
    ring
  rw [hi]

lemma shiftE_eq {x : V3} (hx : x ∈ S2) (hs : s ∈ Icc 0 (S.T x)) (O : Observer) :
    S.shiftE O.b (s,x) = S.e s x := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have hh : s ∈ Icc 0 (S.X (θ,φ)).T := by rw [S.graph]; exact hs
  dsimp only [Physical.shiftE,Physical.pairing]
  rw [S.j_eq (θ,φ) hh, h.density (θ,φ) hs.1, h.representative (θ,φ) hh,
    map_zero,zero_dotProduct,zero_div,mul_zero,sub_zero,mul_zero,zero_mul,add_zero]

end Saturated

end Physical


end

end NullPenrose.ShearedFit
