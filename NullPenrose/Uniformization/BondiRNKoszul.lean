module

public import NullPenrose.Uniformization.BondiRNNormal

/-!
# Koszul formula on the tilted exterior

Translate in retarded time to obtain a transverse coordinate and
use the affine parameter and two generator labels on the sheet.
Keep the components of the incoming normal at the base point
constant in these coordinates. The remaining Koszul terms vanish
because the outgoing covector has the constant entries (−1,0,0,0).
The formula below differentiates only scalar pairings of the
ambient metric, with no choice of connection coefficients.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open NullPenrose.Characteristic.Momentum (Plane P)

/-- Coordinate transport of the incoming normal along a generator. -/
def frozen (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s t : ℝ) :=
  timeField + (shift Z p ω s 0) • angular Z p ω t 0 +
    (shift Z p ω s 1) • angular Z p ω t 1 +
      tilt Z p ω s • generator Z ω (Z.radius t (sky ω))

def paired (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) (i : Fin 2) (t : ℝ) :=
  metric θ Z.a (Z.radius t (sky ω)) (angular Z p ω t i) (frozen Z p ω s t)

/-- The normal connection in a commuting frame. -/
def Koszul (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) (w : Plane) :=
  ∀ i, HasDerivAt (paired Z p ω s i) (-2*w i) s

lemma frozen_base (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) :
    frozen Z p ω s s = normal Z p ω s := rfl

variable {p : V3 → ℝ} (hp : Generates Z p) (ω : Angle)

include hp in
lemma frozen_normalized (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    metric θ Z.a (Z.radius t (sky ω)) (generator Z ω (Z.radius t (sky ω)))
      (frozen Z p ω s t) = -1 := by
  have hr : Z.a ≤ Z.radius t (sky ω) := (Z.domain ω).ge ht
  rw [frozen,metric_shift,metric_shift,metric_shift,null Z ω hr,
    angular_orthogonal hp ω ht 1,angular_orthogonal hp ω ht 0,metric_symm,killing_energy Z ω hr]
  ring

include hp in
lemma paired_eq (s : ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    paired Z p ω s i t = -projection Z p ω t i +
      (screenMetric Z p ω t *ᵥ shift Z p ω s) i := by
  rw [paired,frozen,metric_shift,metric_shift,metric_shift,along_angular,
    metric_symm _ _ _ _ (generator _ _ _),angular_orthogonal hp ω ht i]
  change -projection Z p ω t i + shift Z p ω s 0 * screenMetric Z p ω t i 0 +
      shift Z p ω s 1 * screenMetric Z p ω t i 1 + _ = _
  rw [mulVec,dotProduct,Fin.sum_univ_two]
  ring

lemma gram_derivative {M : ℝ → M2} {m : M2}
    (hm : ∀ i j, HasDerivAt (fun t => M t i j) (m i j) s) (i j : Fin 2) :
    HasDerivAt (fun t => ((M t)ᵀ * M t) i j) ((mᵀ*M s + (M s)ᵀ*m) i j) s := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.add_apply,Fin.sum_univ_two]
  exact (((hm 0 i).mul (hm 0 j)).add ((hm 1 i).mul (hm 1 j))).congr_deriv (by ring)

lemma gram_velocity {M A : M2} (ha : A.IsSymm) (v : Plane) :
    ((A*M)ᵀ*M + Mᵀ*(A*M)) *ᵥ v =
      (2:ℝ) • (Mᵀ *ᵥ (A *ᵥ (M *ᵥ v))) := by
  rw [transpose_mul,ha.eq,Matrix.mul_assoc,add_mulVec,two_smul,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

variable (N : Beam) (hq : N.θ = θ) (ha : N.a = Z.a)
  (hd : N.d = Z.d ω) (hh : N.H = Z.H ω) (hr : Reconstructed N) (hs : 0 < s)
  (hm : ∀ i j, HasDerivAt (fun t => N.M t i j) (N.Dm s i j) s)
  (hsym : (N.A s).IsSymm)

include hp hq ha hd hh hr hs

lemma derivative_projection (i : Fin 2) :
    HasDerivAt (fun t => projection Z p ω t i) (((N.M s)ᵀ *ᵥ N.Xvec s) i) s := by
  refine (projection_derivative hp ω hs i).congr_deriv ?_
  rw [realization ω N hq ha hd hh hr hs.le,Beam.Xvec,Beam.κ,Beam.y,hq,ha,hd,kY,
    Test.radius,← Z.d_sq]
  simp [mulVec,dotProduct,Fin.sum_univ_two,mul_comm]

include hm

lemma screen_deriv (i j : Fin 2) :
    HasDerivAt (fun t => screenMetric Z p ω t i j)
      (((N.Dm s)ᵀ*N.M s + (N.M s)ᵀ*N.Dm s) i j) s := by
  refine (gram_derivative hm i j).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with t ht
  rw [screen_eq hp ω ht.le,realization ω N hq ha hd hh hr ht.le]

include hsym

theorem paired_deriv (i : Fin 2) :
    HasDerivAt (paired Z p ω s i) (-2 * ((N.M s)ᵀ *ᵥ N.target s) i) s := by
  have hg := mulVec_deriv (screen_deriv hp ω N hq ha hd hh hr hs hm)
    (W := fun _ => shift Z p ω s) (v := 0) (fun j => hasDerivAt_const s _) i
  have he := (derivative_projection hp ω N hq ha hd hh hr hs i).neg.add hg
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [mulVec_zero,Pi.zero_apply,add_zero,← N.A_velocity hs.le,
      gram_velocity hsym,shift_eq hp ω N hq ha hd hh hr hs.le,displacement_frame N hs.le,
      Beam.target,Beam.Vvec,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul]
    ring
  filter_upwards [lt_mem_nhds hs] with t ht
  exact paired_eq hp ω s i ht.le

theorem koszul_iff (w : Plane) :
    Koszul Z p ω s w ↔ P (N.M s) w = N.ρ s • N.target s := by
  have hρ := (N.ρ_pos hs.le).ne'
  constructor
  · intro hw
    have h₁ : w = (N.M s)ᵀ *ᵥ N.target s := funext fun i =>
      mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0)
        ((hw i).unique (paired_deriv hp ω N hq ha hd hh hr hs hm hsym i))
    rw [h₁,transpose_cof,N.M_det]
  intro ht
  have hu : displacement (N.M s) w = N.target s := by
    rw [displacement,N.M_det,ht,smul_smul,one_div,inv_mul_cancel₀ hρ,one_smul]
  intro i
  refine (paired_deriv hp ω N hq ha hd hh hr hs hm hsym i).congr_deriv ?_
  rw [← hu,transpose_displacement ((N.M_det s).trans_ne hρ)]

omit hp hq ha hd hh hr hs hm hsym in
lemma displacement_diff {M : ℝ → M2} {W : ℝ → Plane}
    (hM : ∀ i j, DifferentiableAt ℝ (fun t => M t i j) s)
    (hw : ∀ i, DifferentiableAt ℝ (fun t => W t i) s)
    (hn : (M s).det ≠ 0) (i : Fin 2) :
    DifferentiableAt ℝ (fun t => displacement (M t) (W t) i) s := by
  have hρ : DifferentiableAt ℝ (fun t => (M t).det) s := by
    simp_rw [det_fin_two]
    exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
  apply ((differentiableAt_const 1).div hρ hn).mul
  fin_cases i
  · exact ((hM 1 1).mul (hw 0)).sub ((hM 1 0).mul (hw 1))
  · exact ((hM 0 0).mul (hw 1)).sub ((hM 0 1).mul (hw 0))

omit hsym in
lemma shift_diff (i : Fin 2) :
    DifferentiableAt ℝ (fun t => shift Z p ω t i) s := by
  have hm' := fun i j => (hm i j).differentiableAt
  have hp' := fun i => (derivative_projection hp ω N hq ha hd hh hr hs i).differentiableAt
  have hn := (N.M_det s).trans_ne (N.ρ_pos hs.le).ne'
  have hh' := displacement_diff hm' hp' hn
  have hmT (i j : Fin 2) : DifferentiableAt ℝ (fun t => (N.M t)ᵀ i j) s := hm' j i
  refine (displacement_diff hmT hh' (by rwa [det_transpose]) i).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with t ht
  rw [shift,← realization ω N hq ha hd hh hr ht.le]
  rfl

omit hsym in
lemma paired_velocity {v : Plane}
    (hv : ∀ i, HasDerivAt (fun t => shift Z p ω t i) (v i) s) (i : Fin 2) :
    HasDerivAt (paired Z p ω s i) (-(screenMetric Z p ω s *ᵥ v) i) s := by
  have hv' (j : Fin 2) : HasDerivAt
      (fun t => (shift Z p ω s - shift Z p ω t) j) ((-v) j) s :=
    (hv j).const_sub _
  refine ((mulVec_deriv (screen_deriv hp ω N hq ha hd hh hr hs hm)
    (W := fun t => shift Z p ω s - shift Z p ω t) hv' i).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [sub_self,mulVec_zero,Pi.zero_apply,zero_add,mulVec_neg,Pi.neg_apply]
  filter_upwards [lt_mem_nhds hs] with t ht
  rw [paired_eq hp ω s i ht.le,mulVec_sub,Pi.sub_apply,screen_eq hp ω ht.le,
    shift_eq hp ω N hq ha hd hh hr ht.le,projection_eq_Y hp ω N hq ha hd hh hr ht.le,
    ← realization ω N hq ha hd hh hr ht.le,displacement_dual N ht.le]
  ring

omit hsym in
theorem koszul_connection (w : Plane) :
    Koszul Z p ω s w ↔ NormalConnection Z p ω s w := by
  constructor
  · intro hw
    refine ⟨_,fun i => (shift_diff hp ω N hq ha hd hh hr hs hm i).hasDerivAt,?_⟩
    ext i
    have hw' := (hw i).unique (paired_velocity hp ω N hq ha hd hh hr hs hm
      (v := fun j => deriv (fun t => shift Z p ω t j) s)
      (fun j => (shift_diff hp ω N hq ha hd hh hr hs hm j).hasDerivAt) i)
    rw [Pi.smul_apply,smul_eq_mul]
    linarith only [hw']
  rintro ⟨v,hv,he⟩ i
  refine (paired_velocity hp ω N hq ha hd hh hr hs hm hv i).congr_deriv ?_
  rw [← he,Pi.smul_apply,smul_eq_mul,neg_mul]

end Exterior

end NullPenrose.ShearedFit.RN
