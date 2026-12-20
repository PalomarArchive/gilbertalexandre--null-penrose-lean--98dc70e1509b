module

public import NullPenrose.Uniformization.FGClock

public import NullPenrose.ShearedComplete.RestFlux

/-!
# Finite optical equations in a saturated common sky

The unit terminal expansion fixes the whole affine rescaling. The
normalized coframe, optical tensor, focusing density and null current
are recovered along every finite branch, even before taking its limit.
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

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


variable {S : ℕ → Physical} {C : Clock S} {a : ℝ}

/-- A linear radial law on a finite physical branch has unit slope,
including when the second derivative jumps at the terminal graph. -/
lemma unit_slope {X : ShearRay} {u c : ℝ}
    (he : ∀ s ∈ Icc 0 X.T, X.r s = u + c * s) : c = 1 := by
  have hh : EqOn X.r₁ (fun _ => c) (Ioo 0 X.T) := by
    intro t ht
    refine (X.hasDerivAt_r ht.1.le ht.2.ne).unique ?_
    refine ((((hasDerivAt_id' t).const_mul c).const_add u).congr_deriv
      (show c * 1 = c by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact he _ (Ioo_subset_Icc_self hy)
  have hc := hh.of_subset_closure (X.continuousOn_r₁.mono Icc_subset_Ici_self) continuousOn_const
    Ioo_subset_Icc_self
    (show Icc 0 X.T ⊆ closure (Ioo 0 X.T) by rw [closure_Ioo X.hT.ne])
  exact (hc ⟨X.hT.le,le_rfl⟩).symm.trans (X.r₁_tail le_rfl)

namespace Clock

def Affine (C : Clock S) (a : ℝ) : Prop := ∀ x t, 0 ≤ t → C.v x t = a + t

namespace Affine
variable (h : C.Affine a)
include h

lemma scale_eq (n : ℕ) (x : Sph) : C.scale n x = C.jac n x := by
  obtain ⟨w,hw⟩ := represents x
  have hc : C.jac n x / C.scale n x = 1 := by
    refine unit_slope (X := (S n).X w) (u := C.jac n x * a) ?_
    intro s hs
    rw [← time_eq (S n) hw] at hs
    rw [← ray_eq (S n) hw hs,C.area n x s hs,h _ _ (div_nonneg hs.1 (C.expanding n x).le)]
    ring
  exact ((div_eq_one_iff_eq (C.expanding n x).ne').mp hc).symm

lemma ray_affine (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (S n) x)) :
    ray (S n) x s = s + C.jac n x * a := by
  rw [C.area _ _ _ hs,h _ _ (div_nonneg hs.1 (C.expanding n x).le), h.scale_eq,
    mul_add,mul_div_cancel₀ _ (C.positive _ _).ne',add_comm]

lemma initial_affine (n : ℕ) (x : Sph) : initial (S n) x = C.jac n x * a := by
  change ray (S n) x 0 = _
  rw [h.ray_affine n x ⟨le_rfl,(time_pos _ _).le⟩,zero_add]

lemma intercept_affine (n : ℕ) (x : Sph) : intercept (S n) x = C.jac n x * a :=
  add_left_cancel ((ray_last (S n) x).symm.trans (h.ray_affine n x ⟨(time_pos _ _).le,le_rfl⟩))

lemma delay (n : ℕ) (w : ℝ × ℝ) :
    (S n).u (nVec w.1 w.2) = C.jac n (skyPt w) * a := by
  rw [← h.intercept_affine,intercept,pt_skyPt]

theorem saturated (n : ℕ) : (S n).Saturated := by
  intro p hp
  obtain ⟨θ,φ,rfl⟩ := exists_nVec_eq hp
  have hi : initial (S n) (skyPt (θ,φ)) ^ 2 = _ := initial_sq (S n) (skyPt (θ,φ))
  rw [h.initial_affine,← h.intercept_affine,intercept,pt_skyPt] at hi
  exact hi.symm

lemma time_limit (x : Sph)
    (hcap : Tendsto (fun n => time (S n) x + intercept (S n) x) atTop atTop) :
    Tendsto (fun n => time (S n) x) atTop atTop := by
  have hd : Tendsto (fun n => intercept (S n) x) atTop (𝓝 a) := by
    simp only [h.intercept_affine]
    simpa using (C.measure_limit x).mul_const a
  apply tendsto_atTop.2
  intro b
  filter_upwards [hcap.eventually (eventually_ge_atTop (b+(a+1))),
    hd.eventually (ge_mem_nhds (lt_add_one a))] with n hn hu
  linarith

lemma metric (n : ℕ) (w : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (E ((S n).X w) s)ᵀ * E ((S n).X w) s =
      (s + C.jac n (skyPt w) * a)^2 • (1 : M2) := by
  rw [(h.saturated n).coframe w hs,h.delay,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.smul_mul,Matrix.one_mul,smul_smul,sq]

lemma shape (n : ℕ) (w : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    expansion ((S n).X w) s = (s + C.jac n (skyPt w) * a)⁻¹ • (1 : M2) := by
  have hp := add_pos_of_nonneg_of_pos hs ((S n).upos _ (nVec_dot_self w.1 w.2))
  rw [expansion,(h.saturated n).coframe w hs,(h.saturated n).velocity w hs,Matrix.one_mul,
    ← h.delay]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj] <;> field_simp

end Affine

end Clock

def connection (S : Physical) (x : Sph) (s : ℝ) := tproj (pt x) (S.W s (pt x))

def matter (S : Physical) (x : Sph) (s : ℝ) := S.e s (pt x)

lemma matter_nonneg (S : Physical) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    0 ≤ matter S x s := by
  obtain ⟨w,h⟩ := represents x
  rw [time_eq S h] at hs
  rw [matter,← h]
  exact (S.cone w s hs).1

open Tensor

theorem inverse_round {S : Physical} (h : S.Saturated) (x : Sph) {s : ℝ}
    (hs : s ∈ Icc 0 (time S x)) (v : V3) :
    S.hInv (s,pt x) v = tproj (pt x) v := by
  obtain ⟨w,hw⟩ := represents x
  rw [time_eq S hw] at hs
  rw [← hw,Observer.n]
  have hp := add_pos_of_nonneg_of_pos hs.1 (S.upos _ (nVec_dot_self w.1 w.2))
  refine tangent_ext (axes_frame w) (S.hInv_tan (nVec_dot_self _ _) _ _) (tproj_tangent
    (nVec_dot_self _ _) _) ?_
  rw [project_tangent (axes_frame w),S.hInv_project w hs,h.coframe w hs.1,
    adj_scalar,Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,smul_smul]
  have he : 1 / ((s+S.u (nVec w.1 w.2)) • (1:M2)).det * (s+S.u (nVec w.1 w.2)) *
      (s+S.u (nVec w.1 w.2)) = 1 := by
    simp
    field_simp
  rw [he,one_smul,Matrix.one_mulVec]

theorem rate_round {S : Physical} (h : S.Saturated) (x : Sph) {s : ℝ}
    (hs : s ∈ Icc 0 (time S x)) :
    rate S x s = connection S x s ⬝ᵥ connection S x s + ray S x s ^ 2 * matter S x s := by
  unfold rate Physical.density connection ray matter
  simp only [Function.uncurry,inverse_round h x hs,Real.sq_sqrt (S.q_pos _).le]
  congr 1
  rw [dotProduct_comm,← tproj_dot_tan (tproj_tangent (pt_dot_self x) _)]

end Rest

end NullPenrose.Uniformization.FG
end
