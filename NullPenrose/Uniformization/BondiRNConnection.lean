module

public import NullPenrose.Uniformization.BondiRNKilling

/-!
# The Killing displacement and the normal connection

In affine coordinates the angular component of the Killing field
is minus the metric dual of its negative screen pairing. The
derivative of this actual displacement recovers the normal
connection in the comparison square.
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

/-- Convert a screen covector into coordinate components of its
metric dual using the optical coframe. -/
def raise (M : M2) (w : Plane) : Plane := displacement Mᵀ (displacement M w)

lemma transpose_displacement {M : M2} (h : M.det ≠ 0) (w : Plane) :
    Mᵀ *ᵥ displacement M w = w := by
  rw [det_fin_two] at h
  ext i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,displacement,P,det_fin_two] <;>
    field_simp <;> ring

lemma transpose_cof (M : M2) (w : Plane) : P M (Mᵀ *ᵥ w) = M.det • w := by
  ext i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,P,det_fin_two] <;> ring

lemma frame_raise {M : M2} (h : M.det ≠ 0) (w : Plane) :
    M *ᵥ raise M w = displacement M w := by
  have ht : Mᵀ.det ≠ 0 := by rwa [det_transpose]
  exact (by simpa only [raise,transpose_transpose] using transpose_displacement ht (displacement M w))

lemma gram_raise {M : M2} (h : M.det ≠ 0) (w : Plane) : (Mᵀ*M) *ᵥ raise M w = w := by
  rw [← mulVec_mulVec, frame_raise h, transpose_displacement h]

lemma mulVec_deriv {M : ℝ → M2} {W : ℝ → Plane} {B : M2} {v : Plane}
    (hm : ∀ i j, HasDerivAt (fun t => M t i j) (B i j) s)
    (hw : ∀ i, HasDerivAt (fun t => W t i) (v i) s) (i : Fin 2) :
    HasDerivAt (fun t => (M t *ᵥ W t) i) ((B *ᵥ W s) i + (M s *ᵥ v) i) s := by
  simp only [mulVec,dotProduct,Fin.sum_univ_two]
  refine (((hm i 0).mul (hw 0)).add ((hm i 1).mul (hw 1))).congr_deriv ?_
  ring

section Covector

variable (N : Beam) (hs : 0 < s) (hn : s ∉ N.X.cuts)

def displacementField (N : Beam) (s : ℝ) := raise (N.M s) (N.Y s)

def velocityField (N : Beam) (s : ℝ) : Plane :=
  fun i => deriv (fun t => displacementField N t i) s

lemma displacement_frame (ht : 0 ≤ s) :
    N.M s *ᵥ displacementField N s = N.Uvec s :=
  frame_raise ((N.M_det s).trans_ne (N.ρ_pos ht).ne') _

lemma displacement_dual (ht : 0 ≤ s) :
    ((N.M s)ᵀ * N.M s) *ᵥ displacementField N s = N.Y s :=
  gram_raise ((N.M_det s).trans_ne (N.ρ_pos ht).ne') _

include hs hn

lemma coordinate_deriv (i : Fin 2) :
    HasDerivAt (fun t => displacementField N t i) (velocityField N s i) s := by
  have h₁ : ∀ i j, HasDerivAt (fun t => (N.M t)ᵀ i j) ((N.Dm s)ᵀ i j) s :=
    fun i j => N.M_diff hs hn j i
  have h₂ : ∀ i, HasDerivAt (fun t => N.Uvec t i) ((N.Xvec s - N.Vvec s) i) s :=
    N.Uvec_diff hs hn
  have hh := P_deriv h₁ h₂ i
  have hρ := (hasDerivAt_const s (1:ℝ)).div (N.X.hasDerivAt_ρ hs hn) (N.ρ_pos hs.le).ne'
  have he : (fun t => displacementField N t i) =
      (fun t => 1 / N.X.ρ t * P (N.M t)ᵀ (N.Uvec t) i) := by
    funext t
    rw [displacementField,raise,displacement,det_transpose,N.M_det,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [velocityField,he]
  exact (hρ.mul hh).differentiableAt.hasDerivAt

lemma velocity_frame :
    N.M s *ᵥ velocityField N s = (2:ℝ) • N.target s := by
  have hder : N.Dm s *ᵥ displacementField N s + N.M s *ᵥ velocityField N s =
      N.Xvec s - N.Vvec s := by
    ext i
    have h := mulVec_deriv (N.M_diff hs hn) (coordinate_deriv N hs hn) i
    refine (h.congr_of_eventuallyEq ?_).unique (N.Uvec_diff hs hn i)
    filter_upwards [lt_mem_nhds hs] with t ht
    rw [displacement_frame N ht.le]
  rw [← N.A_velocity hs.le,← mulVec_mulVec,displacement_frame N hs.le] at hder
  change N.Vvec s + N.M s *ᵥ velocityField N s = _ at hder
  rw [Beam.target]
  ext i
  have hi := congrFun hder i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  linarith

theorem connection_iff (w : Plane) :
    P (N.M s) w = N.ρ s • N.target s ↔
      (2:ℝ) • w = ((N.M s)ᵀ * N.M s) *ᵥ velocityField N s := by
  rw [← mulVec_mulVec,velocity_frame N hs hn,mulVec_smul]
  have he : ((2:ℝ) • w = (2:ℝ) • ((N.M s)ᵀ *ᵥ N.target s)) ↔
      w = (N.M s)ᵀ *ᵥ N.target s := smul_right_inj (by norm_num)
  rw [he]
  constructor
  · intro h
    have hr := (N.ρ_pos hs.le).ne'
    have hd : displacement (N.M s) w = N.target s := by
      rw [displacement,N.M_det,h,smul_smul,one_div,inv_mul_cancel₀ hr,one_smul]
    rw [← hd,transpose_displacement ((N.M_det s).trans_ne hr)]
  intro h
  rw [h,transpose_cof,N.M_det]

end Covector

/-- Metric of the explicit affine screen, without reference to any
optical comparison current. -/
def screenMetric (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) : M2 :=
  Matrix.of fun i j => metric θ Z.a (Z.radius s (sky ω))
    (screenJet Z p ω s (Z.basis ω i)) (screenJet Z p ω s (Z.basis ω j))

def shift (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) :=
  raise (coframe Z ω (Z.radius s (sky ω))) (projection Z p ω s)

/-- The normal connection of the immersed sheet, in the
Killing-field formula 2w = q V'. -/
def NormalConnection (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) (w : Plane) :=
  ∃ v : Plane, (∀ i, HasDerivAt (fun t => shift Z p ω t i) (v i) s) ∧
    (2:ℝ) • w = screenMetric Z p ω s *ᵥ v

variable {p : V3 → ℝ} (hp : Generates Z p)

include hp

lemma screen_eq (ω : Angle) (hs : 0 ≤ s) :
    screenMetric Z p ω s =
      (coframe Z ω (Z.radius s (sky ω)))ᵀ * coframe Z ω (Z.radius s (sky ω)) :=
  Matrix.ext (induced_affine hp ω hs)

lemma shift_dual (h : Realized S Z) (ω : Angle) (hs : 0 ≤ s) :
    screenMetric Z p ω s *ᵥ shift Z p ω s = projection Z p ω s := by
  rw [screen_eq hp ω hs]
  exact gram_raise (h.positive ω ((Z.domain ω).ge hs)).ne' _

lemma shift_horizon (ω : Angle) : shift Z p ω 0 = 0 := by
  rw [shift,projection_horizon hp]
  ext i
  fin_cases i <;> simp [raise,displacement,P]

section Beam

variable (ω : Angle) (N : Beam) (hq : N.θ = θ) (ha : N.a = Z.a)
  (hd : N.d = Z.d ω) (hh : N.H = Z.H ω) (hr : Reconstructed N)

omit hp in
lemma realization (hq : N.θ = θ) (ha : N.a = Z.a) (hd : N.d = Z.d ω)
    (hh : N.H = Z.H ω) (hr : Reconstructed N) (hs : 0 ≤ s) :
    N.M s = coframe Z ω (Z.radius s (sky ω)) := by
  rw [hr s hs,Beam.r,Beam.y,hq,ha,hd,hh,coframe,Test.radius,Z.d_sq]

include hq ha hd hh hr

lemma shift_eq (hs : 0 ≤ s) : shift Z p ω s = displacementField N s := by
  rw [shift,projection_eq_Y hp ω N hq ha hd hh hr hs,displacementField,
    realization ω N hq ha hd hh hr hs]

theorem normal_connection_iff (hs : 0 < s) (hn : s ∉ N.X.cuts) (w : Plane) :
    NormalConnection Z p ω s w ↔ P (N.M s) w = N.ρ s • N.target s := by
  rw [connection_iff N hs hn]
  have hj (i : Fin 2) :
      HasDerivAt (fun t => shift Z p ω t i) (velocityField N s i) s := by
    refine (coordinate_deriv N hs hn i).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with t ht
    rw [shift_eq hp ω N hq ha hd hh hr ht.le]
  unfold NormalConnection
  rw [screen_eq hp ω hs.le,← realization ω N hq ha hd hh hr hs.le]
  constructor
  · rintro ⟨v,hv,h⟩
    exact h.trans (congrArg (((N.M s)ᵀ * N.M s) *ᵥ ·) (funext fun i => (hv i).unique (hj i)))
  exact fun h => ⟨_,hj,h⟩

end Beam

end Exterior

end NullPenrose.ShearedFit.RN
