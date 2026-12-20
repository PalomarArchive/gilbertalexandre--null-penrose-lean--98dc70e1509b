module

public import NullPenrose.Restart.PulseTensor

/-!
# An actual smooth nonround screen with the prescribed area and terminal cut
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


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Amplitude

variable (C : Amplitude) {δ T : ℝ} (hδ : 0 < δ) (hT : 2*δ ≤ T)
include hδ hT in
theorem terminal (x : ℝ) :
    C.r (δ,x) (T/δ) = C.b+T ∧ C.speed (δ,x) (T/δ) = δ := by
  obtain ⟨hr,hv⟩ := C.r_tail (p := (δ,x)) hδ.le ((le_div_iff₀ hδ).mpr hT)
  rw [hr,hv,mul_div_cancel₀ _ hδ.ne']
  exact ⟨rfl,rfl⟩

def screen : ScreenMetric where
  T _ := T
  R _ := C.b + T
  q := conformalTensor C.area δ 1
  time := contDiff_const
  size := contDiff_const
  smooth := (tensor_smooth C.area_smooth δ 1).of_le (by norm_num)
  hT _ _ := (mul_pos zero_lt_two hδ).trans_le hT
  hR _ _ := add_pos C.b_pos ((mul_pos zero_lt_two hδ).trans_le hT)
  symmetric η s _ := by rw [tensor_block]; simp
  det_pos η s _ := by rw [tensor_block]; simpa using sq_pos_of_pos (C.area_pos (δ,(sky η) 2) (s/δ))
  tr_pos η s _ := by
    have hs := C.area_pos (δ,(sky η) 2) (s/δ)
    rw [tensor_block]
    simpa [Matrix.trace] using add_pos hs hs
  graph η := by rw [tensor_block,one_mul,area,(C.terminal hδ hT _).1]
  normalized η := by
    have hy : 0 ≤ T/δ := (zero_le_two.trans ((le_div_iff₀ hδ).mpr hT))
    rw [tensor_radial C.area_smooth,tensor_block,C.area_first hδ.le hy,
      (C.terminal hδ hT _).1,(C.terminal hδ hT _).2]
    simp [Matrix.trace]
    field_simp
    ring


theorem screen_block (η : Angle) (s : ℝ) :
    skyBlock (C.screen hδ hT).q η s =
      C.area (δ,(sky η) 2) (s/δ) • (1:M2) := by
  change skyBlock (conformalTensor C.area δ 1) η s = _
  rw [tensor_block,one_mul]

theorem screen_volume (s : ℝ) (η : Angle) :
    (C.screen hδ hT).rawVolume (s,sky η) = C.area (δ,(sky η) 2) (s/δ) := by
  rw [ScreenMetric.rawVolume,ScreenMetric.rawDet]
  change Real.sqrt (Screen.det (nVec η.1 η.2) (tangentPart (nVec η.1 η.2) _)) = _
  rw [det_block (axes_frame η)]
  change Real.sqrt (skyBlock (C.screen hδ hT).q η s).det = _
  rw [C.screen_block]
  simpa using Real.sqrt_sq (C.area_pos (δ,(sky η) 2) (s/δ)).le

theorem screen_root {s : ℝ} (hs : s ∈ Icc 0 T) (η : Angle) :
    skyBlock (C.screen hδ hT).root η s = C.r (δ,(sky η) 2) (s/δ) • (1:M2) := by
  rw [ScreenMetric.root_block]
  exact root_affine (C.r_pos _ _) (C.screen_block hδ hT η s)
    ((C.screen hδ hT).volume_sq η hs) ((C.screen hδ hT).scale_sq η hs)
    ((C.screen hδ hT).volume_pos _) ((C.screen hδ hT).scale_pos _)

theorem screen_j (η : Angle) {s : ℝ} (hs : 0 ≤ s) :
    (C.screen hδ hT).j η s =
      C.weight ((sky η) 2) * C.power (δ,(sky η) 2) (s/δ) /
        (C.r (δ,(sky η) 2) (s/δ) * δ^2) := by
  have hy := div_nonneg hs hδ.le
  have hp := C.r_pos (δ,(sky η) 2) (s/δ)
  rw [ScreenMetric.j,C.screen_block]
  change metricFocus _ (skyBlock (radial (conformalTensor C.area δ 1)) η s)
    (skyBlock (radial (radial (conformalTensor C.area δ 1))) η s) = _
  rw [tensor_radial C.area_smooth,tensor_radial (dy_smooth C.area_smooth),
    tensor_block,tensor_block,metricFocus,metricShape,metricShape,
    inverse_scalar _ (C.area_pos _ _).ne',C.area_first hδ.le hy,C.area_second hδ.le hy]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.trace_smul,
    smul_eq_mul,Matrix.trace_one,Fintype.card_fin,area]
  field_simp
  ring


theorem screen_area : (C.screen hδ hT).aC = C.a := by
  have hh (η : Angle) : Real.sqrt (skyBlock (C.screen hδ hT).q η 0).det =
      (C.b-C.weight ((sky η) 2))^2 := by
    rw [C.screen_block,zero_div]
    simpa [area,C.r_initial (p := (δ,(sky η) 2)) hδ.le] using
      Real.sqrt_sq (C.area_pos (δ,(sky η) 2) 0).le
  simp_rw [ScreenMetric.aC,hh,C.horizon,Real.sqrt_sq C.ha.le]

theorem screen_shape (η : Angle) {s : ℝ} (hs : 0 ≤ s) :
    (C.screen hδ hT).B η s = (C.expansion (δ,(sky η) 2) (s/δ) / δ) • (1:M2) := by
  rw [ScreenMetric.B,C.screen_block]
  change metricShape _ (skyBlock (radial (conformalTensor C.area δ 1)) η s) = _
  rw [tensor_radial C.area_smooth,tensor_block,metricShape,
    inverse_scalar _ (C.area_pos _ _).ne',
    C.area_expansion hδ.le (div_nonneg hs hδ.le)]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
  congr 1
  have hp := C.area_pos (δ,(sky η) 2) (s/δ)
  field_simp

theorem screen_shape_jet (η : Angle) {s : ℝ} (hs : 0 ≤ s) (i : Fin 2) :
    (C.screen hδ hT).dB η s i =
      (dx C.expansion (δ,(sky η) 2) (s/δ) * axes η i 2 / δ) • (1:M2) := by
  have hB := C.screen_shape hδ hT η hs
  have hp := C.area_pos (δ,(sky η) 2) (s/δ)
  rw [ScreenMetric.dB,shapeJet,← ScreenMetric.B,hB,C.screen_block]
  change _ * ((1/2:ℝ) • angularJet (radial (conformalTensor C.area δ 1)) η s i -
    angularJet (conformalTensor C.area δ 1) η s i * _) = _
  rw [tensor_radial C.area_smooth,tensor_jet C.area_smooth,
    tensor_jet (dy_smooth C.area_smooth),inverse_scalar _ hp.ne',
    C.area_mixed hδ.le (div_nonneg hs hδ.le)]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,← sub_smul]
  congr 1
  field_simp
  ring


theorem screen_beta (η : Angle) {s : ℝ} (hs : 0 ≤ s) (i : Fin 2) :
    (C.screen hδ hT).beta η s i = -(dx C.expansion (δ,(sky η) 2) (s/δ) *
      axes η i 2 / δ) := by
  have hc (j : Fin 2) : covariantShape ((C.screen hδ hT).B η s)
      ((C.screen hδ hT).dB η s) ((C.screen hδ hT).Γ η s) j =
      (C.screen hδ hT).dB η s j := by
    rw [covariantShape,C.screen_shape hδ hT η hs,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,add_sub_cancel_right]
  rw [ScreenMetric.beta,codazzi]
  simp_rw [hc,C.screen_shape_jet hδ hT η hs]
  fin_cases i <;> simp [Matrix.trace,Fin.sum_univ_two] <;> ring

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
