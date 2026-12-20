module

public import NullPenrose.Restart.CornerTransform
public import NullPenrose.Characteristic.QuasilinearPerturbation

/-!
# Regular normalization and recentering of the characteristic operator
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def window : ContDiffBump (2:ℝ) where
  rIn := 1
  rOut := 3/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- A global smooth extension of the reciprocal lapse near the two axes. -/
def reciprocal (s : ℝ) := (window s * s + (1 - window s)*2)⁻¹

theorem reciprocal_pos (s : ℝ) : 0 < reciprocal s := by
  rw [reciprocal,inv_pos]
  by_cases h : window s = 0
  · simp [h]
  have hs : 0 < s := by
    have hx : dist s 2 < 3/2 := lt_of_not_ge fun h' => h (window.zero_of_le_dist h')
    rw [Real.dist_eq,abs_lt] at hx
    linarith
  exact add_pos_of_pos_of_nonneg
    (mul_pos (lt_of_le_of_ne window.nonneg (Ne.symm h)) hs)
    (mul_nonneg (sub_nonneg.mpr window.le_one) (by norm_num))

theorem reciprocal_smooth : ContDiff ℝ ∞ reciprocal := by
  have hs := window.contDiff (n := ⊤)
  exact ((hs.mul contDiff_id).add ((contDiff_const.sub hs).mul contDiff_const)).inv
    (fun s => (inv_pos.mp (reciprocal_pos s)).ne')

theorem reciprocal_eq {s : ℝ} (h : s ∈ Icc 1 3) : reciprocal s = s⁻¹ := by
  have hw : window s = 1 := window.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(1:ℝ) ≤ _ ∧ _ ≤ 1
    constructor <;> linarith [h.1,h.2])
  simp [reciprocal,hw]

def readings (L : ℝ) (z : Bundle F) (i : Slot) :=
  (slope L i).1 • z.2.1 + ∑ j, (slope L i).2 j • z.2.2 j

theorem readings_smooth (L : ℝ) : ContDiff ℝ ∞ (readings (F := F) L) := by
  unfold readings
  fun_prop

theorem readings_jet (L : ℝ) (u : Point → F) (p : Point) (i : Slot) :
    readings L (firstJet u p) i = along (slope L i) u p := by
  rw [along]
  conv_rhs => rw [← decompose (slope L i)]
  rw [Fin.sum_univ_succ,map_add,map_smul,map_sum]
  simp only [map_smul,direction,coords,Fin.cases_zero,Fin.cases_succ]
  rfl

theorem lapse_smooth (L : ℝ) : ContDiff ℝ ∞ (lapse L) := by
  have h := transform_smooth L
  unfold lapse
  fun_prop

theorem drift_smooth (L : ℝ) : ContDiff ℝ ∞ (drift L) := by
  have h := transform_smooth L
  unfold drift cross
  fun_prop

theorem sectionMatrix_smooth (L : ℝ) : ContDiff ℝ ∞ (sectionMatrix L) := by
  have h := transform_smooth L
  unfold sectionMatrix
  fun_prop

namespace Principal

variable (P : Principal F)

def table (L : ℝ) (z : Point × F) := P.metric (decode L z.1,z.2)

def factor (L : ℝ) (z : Point × F) := reciprocal (lapse L (P.table L z))

def normalized (L : ℝ) : Operator F where
  B z := P.factor L z • drift L (P.table L z)
  C z := P.factor L z • sectionMatrix L (P.table L z)
  R z := -(P.factor L (z.1,z.2.1) • P.source (decode L z.1,z.2.1, readings L z.2))

theorem table_smooth (L : ℝ) : ContDiff ℝ ∞ (P.table L) :=
  P.metric_smooth.comp (((decode L).contDiff.comp contDiff_fst).prodMk contDiff_snd)

theorem factor_smooth (L : ℝ) : ContDiff ℝ ∞ (P.factor L) :=
  reciprocal_smooth.comp ((lapse_smooth L).comp (P.table_smooth L))

theorem normalized_regular (L : ℝ) : (P.normalized L).Regular := by
  have h := P.table_smooth L
  have h' := P.factor_smooth L
  refine ⟨h'.fun_smul ((drift_smooth L).comp h), h'.fun_smul ((sectionMatrix_smooth L).comp h), ?_⟩
  have h₀ := P.source_smooth
  have h₁ := readings_smooth (F := F) L
  dsimp only [normalized]
  fun_prop

theorem normalized_axis {L : ℝ} {p : Point} {u : F}
    (h : Canonical (P.table L (p,u))) :
    (P.normalized L).B (p,u) = 0 ∧
      (P.normalized L).C (p,u) 0 0 = (L^2)⁻¹ ∧
      ∀ i : Fin 2, (P.normalized L).C (p,u) 0 i.succ = 0 := by
  simp only [normalized,factor,h.drift_value,smul_zero,h.lapse_value,
    reciprocal_eq (show (2:ℝ) ∈ Icc 1 3 by constructor <;> norm_num),
    Pi.smul_apply,smul_eq_mul,h.section_value,h.section_mixed,mul_zero]
  exact ⟨trivial,by ring,fun _ => trivial⟩

variable {L : ℝ} {p : Point} {u : Point → F}

theorem decoded_op (hL : 0 < L) (hu : ContDiffAt ℝ ∞ u p) :
    P.op (u ∘ encode L) (decode L p) =
      (-lapse L (P.table L (p,u p))) • along time (along time u) p +
        spatialPart (drift L (P.table L (p,u p))) (sectionMatrix L (P.table L (p,u p)))
          u p - P.source (decode L p,u p, readings L (firstJet u p)) := by
  have h : ContDiffAt ℝ ∞ u (encode L (decode L p)) := by rwa [encode_decode hL]
  have h₁ : first (u ∘ encode L) (decode L p) = readings L (firstJet u p) := by
    funext i
    rw [first, first_comp _ (h.differentiableAt (by simp)), encode_decode hL, readings_jet]
    rfl
  have h₂ : second (u ∘ encode L) (decode L p) =
      fun i j => along (slope L i) (along (slope L j) u) p := by
    funext i j
    rw [second, second_comp _ h, encode_decode hL]
    rfl
  rw [op, h₁, h₂, Function.comp_apply, encode_decode hL, transformed L _ hu]
  rfl

theorem spatial_scaled (c : ℝ) (B : Space) (C : Coeff) (u : Point → F) (p : Point) :
    spatialPart (c • B) (c • C) u p = c • spatialPart B C u p := by
  simp only [spatialPart, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_add, smul_smul]

/-- Equality of residuals under the spacelike change of variables,
including the precise normalization of the prescribed forcing. -/
theorem normalized_op (hL : 0 < L) (hu : ContDiffAt ℝ ∞ u p)
    (hs : lapse L (P.table L (p,u p)) ∈ Icc 1 3) :
    (P.normalized L).op u p = -(P.factor L (p,u p) •
      P.op (u ∘ encode L) (decode L p)) := by
  rw [P.decoded_op hL hu,Operator.op]
  simp only [normalized,firstJet]
  have hi : P.factor L (p,u p) * lapse L (P.table L (p,u p)) = 1 := by
    rw [factor, reciprocal_eq hs, inv_mul_cancel₀ (by linarith [hs.1])]
  rw [spatial_scaled, smul_sub, smul_add, smul_smul, mul_neg, hi, neg_smul, one_smul]
  abel

end Principal

end Chart

end

end NullPenrose.Characteristic.Goursat
