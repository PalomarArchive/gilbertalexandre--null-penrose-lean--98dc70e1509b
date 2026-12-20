module

public import NullPenrose.Uniformization.FGGaussianInitial

/-!
# Stress of the original complementary null normal

Reverse the chart's angular tilt before contracting the Einstein tensor.
The projected Codazzi current and the null Ricci component supply the linear
and quadratic corrections in the screen formula, respectively.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd

variable {I : Input} {z : Base}

/-- Raise the angular shift against the normalized screen. -/
def tilt (I : Input) (z : Base) := invQ I.A.screen z (backShift (dilation I) z.2)

lemma tilt_tan (I : Input) (hz : z.2 ∈ S2) : tilt I z ⬝ᵥ z.2 = 0 :=
  (invQ_plane I.A.screen hz).tangent _

lemma shift_eq (ha : IsAffine I) (hz : z ∈ tube I.A.screen.T) (ht : z.1 < I.A.screen.T z.2) :
    I.shift z = I.τ z • tilt I z := by
  have he : tproj z.2 (read (I.β z)) = tproj z.2 (I.τ z • backShift (dilation I) z.2) := by
    have hh (a : V3) (h : a ⬝ᵥ z.2 = 0) :
        (tproj z.2 (read (I.β z)) - tproj z.2 (I.τ z • backShift (dilation I) z.2)) ⬝ᵥ a = 0 := by
      rw [sub_dotProduct,tproj_dot_tan h,tproj_dot_tan h,read_dot _ (I.β_linear z),β_eq ha hz ht h,
        smul_dotProduct,smul_eq_mul,sub_self]
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    exact hh _ (by rw [sub_dotProduct,tproj_tangent hz.1,tproj_tangent hz.1,sub_zero])
  have hp := invQ_plane I.A.screen (z := z) hz.1
  rw [Input.shift,← plane_self hp,he,plane_self hp,map_smul]
  rfl

/-- Unit complementary null normal in the original gauge, expressed in
the normalized chart up to the reciprocal scale. -/
def untilted (I : Input) (z : Base) : Event :=
  (z.1^2 * (backShift (dilation I) z.2 ⬝ᵥ tilt I z) / 2,1,(-z.1) • tilt I z)

lemma untilted_tan (I : Input) (hz : z.2 ∈ S2) : Tan z.2 (untilted I z) := by
  change (-z.1) • tilt I z ⬝ᵥ z.2 = 0
  rw [smul_dotProduct,tilt_tan I hz,smul_zero]

lemma L_untilted (ha : IsAffine I) (hz : z ∈ tube I.A.screen.T) (ht : z.1 < I.A.screen.T z.2) :
    I.L z (untilted I z) = (I.α z)⁻¹ • other := by
  have h₁ : ((untilted I z).2.2 ⬝ᵥ z.2) = 0 := untilted_tan I hz.1
  rw [Input.L,Input.E,I.τ_split,Input.n,Input.drift,β_eq ha hz ht h₁,
    β_eq ha hz ht (Input.shift_tan hz.1),shift_eq ha hz ht,lapse_eq ha hz,time_eq ha hz]
  simp only [untilted,other,one_smul,map_smul,dotProduct_smul,smul_eq_mul,
    Prod.smul_mk,Prod.mk_add_mk,Prod.mk.injEq,zero_add,mul_one,mul_zero,smul_zero,smul_smul]
  field_simp [(speed_pos I z.2).ne']
  simp
  ring_nf
  simp

lemma normal_stress (T : Tetrad) (M : Raw) (ν : ℝ) (y : Event) {r : ℝ} (hr : 0 < r) :
    T.einstein M ν y (r • ell) (r⁻¹ • other) = T.einstein M ν y ell other := by
  rw [show T.einstein M ν y (r • ell) (r⁻¹ • other) =
    r • T.einstein M ν y ell (r⁻¹ • other) from
      (T.einstein_first M y ν _).map_smul ..,Tetrad.einstein,Tetrad.einstein,
    (T.ricci_last M y ell).map_smul,map_smul]
  simp only [smul_eq_mul]
  field_simp [hr.ne']

lemma source_stress (ha : IsAffine I) (hz : z ∈ tube I.A.screen.T)
    (ht : z.1 < I.A.screen.T z.2) {u v : V3} (F : Frame u v z.2) (ν : ℝ)
    {T : Tetrad} (hT : T.Valid I.M (I.center z)) :
    I.chart.stress ν z u v (untilted I z) = T.einstein I.M ν (I.center z) ell other := by
  rw [I.stress hz F ν (untilted_tan I hz.1),L_untilted ha hz ht,I.frame_l,
    hT.einstein_eq (I.valid hz F),normal_stress _ _ _ _ (I.α_pos z)]

lemma invQ_project {S : ScreenMetric} (w : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec w.1 w.2))) (v : V3) :
    Momentum.project (axes w) (invQ S (s,nVec w.1 w.2) v) =
      inverse (skyBlock S.q w s) *ᵥ Momentum.project (axes w) v := by
  let z := (s,nVec w.1 w.2)
  have hz : z ∈ tube S.T := ⟨nVec_dot_self _ _,hs⟩
  have he : skyBlock S.q w s *ᵥ Momentum.project (axes w) (invQ S z v) =
      Momentum.project (axes w) v := by
    rw [skyBlock,← block_apply (axes_frame w) _ ((invQ_plane S hz.1).tangent _)]
    ext i
    exact invQ_pair hz v (Screen.tangent (axes_frame w) i)
  rw [← he,Matrix.mulVec_mulVec,inverse_left _ (S.det_pos w s hs).ne',one_mulVec]

lemma covector_pair {S : ScreenMetric} (w : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec w.1 w.2))) (v : V3) (J : Fin 2 → ℝ) :
    J ⬝ᵥ Momentum.project (axes w) (invQ S (s,nVec w.1 w.2) v) =
      (inverse (skyBlock S.q w s) *ᵥ J) ⬝ᵥ Momentum.project (axes w) v := by
  have h : (inverse (skyBlock S.q w s))ᵀ = inverse (skyBlock S.q w s) := by
    have he := congrFun (congrFun (S.symmetric w s hs) 0) 1
    simp only [Matrix.transpose_apply] at he
    rw [inverse,Matrix.transpose_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj,he]
  rw [invQ_project w hs,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,h]

lemma chart_stress {C : Gaussian.Chart} {ν : ℝ} (H : C.Admissible ν)
    (w : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec w.1 w.2)))
    {a : Event} (ha : Tan (nVec w.1 w.2) a) :
    C.stress ν (s,nVec w.1 w.2) (axes w 0) (axes w 1) a =
      a.1 * (2 * C.S.j w s) + a.2.1 * stress H (s,nVec w.1 w.2) +
      C.S.Jm C.M.torsion w s ⬝ᵥ Momentum.project (axes w) a.2.2 := by
  let h := H.dominant.convergence
  let D := C.data h
  let z := (s,nVec w.1 w.2)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have hf := axes_frame w
  have hll : D.ricLL z (axes w 0) (axes w 1) = 2 * C.S.j w s :=
    (C.S.collar_ricci h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h) w hs).1
  have hla : Momentum.project (axes w) ((D.incoming ν).mixedRicci z) = C.S.Jm C.M.torsion w s :=
    C.S.collar_current h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h) ν w hs
  have hx : D.Tube z := hz
  rw [C.stress_eq h hz hf ν ha,Horizon.Data.stress,hll,← D.energy_eq hx hf,D.ricLA_eq ν hx hf ha,
    dotProduct_comm _ a.2.2,Tilt.project_dot hf (show a.2.2 ⬝ᵥ _ = 0 from ha),hla,dotProduct_comm]
  rfl

lemma mixed_chart {ν : ℝ} (H : I.chart.Admissible ν) (w : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (I.chart.S.T (nVec w.1 w.2))) :
    Rest.Screen.mixed I.chart.S I.chart.M.torsion (stress H) (backShift (dilation I)) w s =
      I.chart.stress ν (s,nVec w.1 w.2) (axes w 0) (axes w 1)
        (untilted I (s,nVec w.1 w.2)) := by
  let z := (s,nVec w.1 w.2)
  have hx : z.2 ∈ S2 := nVec_dot_self _ _
  rw [chart_stress H w hs (untilted_tan I hx)]
  dsimp only [Rest.Screen.mixed,untilted]
  rw [dotProduct_comm _ (tilt _ _),Tilt.project_dot (axes_frame w) (tilt_tan I hx),
    project_smul,dotProduct_smul,smul_eq_mul,tilt,covector_pair (S := I.A.screen) w hs,
    invQ_project (S := I.A.screen) w hs]
  dsimp only [Input.chart,z]
  ring

theorem mixed_source {ν : ℝ} (H : I.chart.Admissible ν) (ha : IsAffine I)
    (w : ℝ × ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (I.chart.S.T (nVec w.1 w.2)))
    {T : Tetrad} (hT : T.Valid I.M (I.center (s,nVec w.1 w.2))) :
    Rest.Screen.mixed I.chart.S I.chart.M.torsion (stress H) (backShift (dilation I)) w s =
      T.einstein I.M ν (I.center (s,nVec w.1 w.2)) ell other := by
  have hz : (s,nVec w.1 w.2) ∈ tube I.A.screen.T := ⟨nVec_dot_self _ _,Ioo_subset_Icc_self hs⟩
  exact (mixed_chart H w hz.2).trans (source_stress ha hz hs.2 (axes_frame w) ν hT)

end GaussianEnd

end NullPenrose.Uniformization.FG
end
