module

public import NullPenrose.Uniformization.FGSheetArea

/-!
# Affine scale and the first moment of focusing

The physical coframe reaches unit radial speed at its terminal cut.
Pass through an overlapping, longer strip to differentiate the same
profile there. This identifies the affine scale by the terminal speed
and gives the delay formula as an integral of the concavity defect.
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


open AngularFlow

lemma ray_reg (S : Physical) (x : Sph) : ContDiff ℝ 2 (ray S x) :=
  (S.q_C2.sqrt (fun _ => (S.q_pos _).ne')).comp (contDiff_id.prodMk contDiff_const)

lemma ray_velocity (S : Physical) (x : Sph) {w : ℝ × ℝ} (hw : Observer.n w = pt x)
    {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    deriv (ray S x) s = (S.X w).r₁ s := by
  have hx : EqOn (deriv (ray S x)) (S.X w).r₁ (Ioo 0 (S.X w).T) := by
    intro t ht
    apply HasDerivAt.deriv
    refine ((S.X w).hasDerivAt_r ht.1.le ht.2.ne).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact ray_eq S hw (by rw [time_eq S hw]; exact Ioo_subset_Icc_self hu)
  rw [time_eq S hw] at hs
  exact hx.of_subset_closure ((ray_reg S x).continuous_deriv (by norm_num)).continuousOn
    ((S.X w).continuousOn_r₁.mono Icc_subset_Ici_self) Ioo_subset_Icc_self
    (show Icc 0 (S.X w).T ⊆ closure (Ioo 0 (S.X w).T) by rw [closure_Ioo (S.X w).hT.ne]) hs

lemma ray_final_speed (S : Physical) (x : Sph) : deriv (ray S x) (time S x) = 1 := by
  obtain ⟨w,hw⟩ := represents x
  rw [ray_velocity S x hw ⟨(time_pos _ _).le,le_rfl⟩,time_eq S hw,(S.X w).r₁_tail le_rfl]

lemma ray_concave (S : Physical) (x : Sph) {s : ℝ} (hs : s ∈ Ioo 0 (time S x)) :
    deriv (deriv (ray S x)) s ≤ 0 := by
  obtain ⟨w,hw⟩ := represents x
  have he : deriv (ray S x) =ᶠ[𝓝 s] (S.X w).r₁ :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hs.1 hs.2)).mono fun _ hu => ray_velocity S x hw (Ioo_subset_Icc_self hu)
  rw [time_eq S hw] at hs
  rw [he.deriv_eq,((S.X w).hasDerivAt_r₁ hs.1 hs.2.ne).deriv,(S.X w).focus_off hs.1 hs.2.ne]
  have hσ : 0 ≤ (S.X w).σ2 s := div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(S.X w).hj0 s]) ((S.X w).r_pos hs.1.le).le

namespace Exhaustion
namespace OnSheet

variable {A : Data} {B : A.Atlas} {a : ℝ} {D : Exhaustion B a} {O : Observer}
  {G : A.GeneratorFlow 1} {P : Sheet} (H : D.OnSheet O G P)

def profile (n : ℕ) (x : Sph) (t : ℝ) :=
  ray (D.sheet n) x ((H n).scale (pt x) * t) / (D.rawLabels_oriented O G n).measure (pt x)

lemma profile_reg (n : ℕ) (x : Sph) : ContDiff ℝ 2 (H.profile n x) :=
  ((ray_reg _ _).comp (contDiff_const.mul contDiff_id)).div_const _

lemma in_strip (n : ℕ) (x : Sph) {t : ℝ} (ht : t ∈ Icc 0 (H.stop n x)) :
    (H n).scale (pt x) * t ∈ Icc 0 (time (D.sheet n) x) :=
  ⟨mul_nonneg ((H n).positive x).le ht.1,(mul_comm _ _).trans_le
    ((le_div_iff₀ ((H n).positive x)).mp ht.2)⟩

lemma profile_eq (n : ℕ) (x : Sph) :
    EqOn (P.radius ((D.rawLabels O G n).φ x)) (H.profile n x) (Icc 0 (H.stop n x)) := by
  intro t ht
  rw [profile,(H n).area (D.rawLabels_oriented O G n) x (H.in_strip n x ht),
    mul_div_cancel_left₀ _ ((H n).positive x).ne',
    mul_div_cancel_left₀ _ ((D.rawLabels_oriented O G n).measure_pos x).ne']

lemma profile_derivative (n : ℕ) (x : Sph) (t : ℝ) :
    deriv (H.profile n x) t = deriv (ray (D.sheet n) x) ((H n).scale (pt x)*t) *
      (H n).scale (pt x) / (D.rawLabels_oriented O G n).measure (pt x) := by
  have h := (ray_reg (D.sheet n) x).differentiable (by norm_num)
  have hv := ((h _).hasDerivAt.comp t
    ((hasDerivAt_id' t).const_mul ((H n).scale (pt x)))).div_const
      ((D.rawLabels_oriented O G n).measure (pt x))
  rw [mul_one] at hv
  exact hv.deriv

lemma profile_final (n : ℕ) (x : Sph) : deriv (H.profile n x) (H.stop n x) =
    (H n).scale (pt x) / (D.rawLabels_oriented O G n).measure (pt x) := by
  rw [profile_derivative,stop,mul_div_cancel₀ _ ((H n).positive _).ne',ray_final_speed,one_mul]

lemma germ (n : ℕ) (x : Sph) {t : ℝ} (ht : t ∈ Ioo 0 (H.stop n x)) :
    P.radius ((D.rawLabels O G n).φ x) =ᶠ[𝓝 t] H.profile n x := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact H.profile_eq n x (Ioo_subset_Icc_self hu)

include H in
lemma radius_reg (h : B.AlignedJets) (y : Sph) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (P.radius y) t := by
  obtain ⟨n,hn⟩ := (H.uniform_exhaustion h t).exists
  obtain ⟨x,rfl⟩ := (D.rawLabels O G n).φ.surjective y
  exact (H.profile_reg n x).contDiffAt.congr_of_eventuallyEq (H.germ n x ⟨ht,hn x⟩)

lemma derivative_eq (h : B.AlignedJets) (n : ℕ) (x : Sph) {t : ℝ} (ht : t ∈ Icc 0 (H.stop n x)) :
    deriv (P.radius ((D.rawLabels O G n).φ x)) t = deriv (H.profile n x) t := by
  have hu := uniqueDiffOn_Icc (H.stop_pos n x) t ht
  have hd : DifferentiableAt ℝ (P.radius ((D.rawLabels O G n).φ x)) t := by
    rcases ht.1.eq_or_lt with hz|hp
    · subst t
      exact P.initial _
    exact (H.radius_reg h _ hp).differentiableAt (by norm_num)
  have hp := (H.profile_reg n x).differentiable (by norm_num) t
  exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans
    ((hp.hasDerivAt.hasDerivWithinAt.congr (H.profile_eq n x) (H.profile_eq n x ht)).derivWithin hu)

/-- The terminal expansion fixes the change of affine parameter. -/
theorem terminal_scale (h : B.AlignedJets) (n : ℕ) (x : Sph) :
    (H n).scale (pt x) = (D.rawLabels_oriented O G n).measure (pt x) *
      deriv (P.radius ((D.rawLabels O G n).φ x)) (H.stop n x) := by
  rw [H.derivative_eq h n x ⟨(H.stop_pos n x).le,le_rfl⟩,H.profile_final,
    mul_div_cancel₀ _ ((D.rawLabels_oriented O G n).measure_pos x).ne']

lemma profile_concave (n : ℕ) (x : Sph) {t : ℝ} (ht : t ∈ Ioo 0 (H.stop n x)) :
    deriv (deriv (H.profile n x)) t ≤ 0 := by
  let r := (H n).scale (pt x)
  let k := (D.rawLabels_oriented O G n).measure (pt x)
  have hr : 0 < r := (H n).positive _
  have hk : 0 < k := (D.rawLabels_oriented O G n).measure_pos _
  have hs : r*t ∈ Ioo 0 (time (D.sheet n) x) :=
    ⟨mul_pos hr ht.1,(mul_comm r t).trans_lt ((lt_div_iff₀ hr).mp ht.2)⟩
  have hc : ContDiff ℝ 1 (deriv (ray (D.sheet n) x)) := (ray_reg _ _).deriv'
  have hd := ((((hc.differentiable one_ne_zero _).hasDerivAt.comp t
    ((hasDerivAt_id' t).const_mul r)).mul_const r).div_const k)
  have he : HasDerivAt (deriv (H.profile n x)) _ t :=
    hd.congr_of_eventuallyEq (Eventually.of_forall (H.profile_derivative n x))
  rw [he.deriv,mul_one]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (ray_concave _ _ hs) hr.le) hr.le) hk.le

include H in
theorem concave (h : B.AlignedJets) (y : Sph) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (P.radius y)) t ≤ 0 := by
  obtain ⟨n,hn⟩ := (H.uniform_exhaustion h t).exists
  obtain ⟨x,rfl⟩ := (D.rawLabels O G n).φ.surjective y
  rw [(H.germ n x ⟨ht,hn x⟩).deriv.deriv_eq]
  exact H.profile_concave n x ⟨ht,hn x⟩

lemma integrated_deflection (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (T : ℝ) :
    (∫ t in (0:ℝ)..T, t * (-deriv (deriv f) t)) = f T - T*deriv f T - f 0 := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hg : Continuous (fun t => t * (-deriv (deriv f) t)) :=
    continuous_id.mul (hd.continuous_deriv le_rfl).neg
  have he (t : ℝ) : HasDerivAt (fun u => f u - u * deriv f u)
      (t * (-deriv (deriv f) t)) t := by
    refine (((hf.differentiable (by norm_num) t).hasDerivAt).sub
      ((hasDerivAt_id' t).mul (hd.differentiable one_ne_zero t).hasDerivAt)).congr_deriv ?_
    ring
  simpa only [zero_mul,sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => he t) (hg.intervalIntegrable 0 T)

/-- The difference between the optical intercept and the initial
radius is the first moment of the concavity defect. -/
theorem delay_integral (n : ℕ) (x : Sph) :
    intercept (D.sheet n) x - initial (D.sheet n) x =
      (D.rawLabels_oriented O G n).measure (pt x) *
        ∫ t in (0:ℝ)..H.stop n x,
          t * (-deriv (deriv (P.radius ((D.rawLabels O G n).φ x))) t) := by
  have he : (∫ t in (0:ℝ)..H.stop n x,
      t * (-deriv (deriv (P.radius ((D.rawLabels O G n).φ x))) t)) =
      ∫ t in (0:ℝ)..H.stop n x, t * (-deriv (deriv (H.profile n x)) t) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le (H.stop_pos n x).le]
    filter_upwards [Measure.ae_ne MeasureTheory.volume (H.stop n x)] with t ht ht'
    rw [(H.germ n x ⟨ht'.1,lt_of_le_of_ne ht'.2 ht⟩).deriv.deriv_eq]
  rw [he,integrated_deflection _ (H.profile_reg n x),H.profile_final]
  have hk := (D.rawLabels_oriented O G n).measure_pos x
  have hd := (H n).positive x
  simp only [profile,stop,mul_div_cancel₀ _ hd.ne',mul_zero,ray_last]
  change _ - ray (D.sheet n) x 0 = _
  field_simp
  ring

end OnSheet
end Exhaustion
end Rest

end NullPenrose.Uniformization.FG
end
