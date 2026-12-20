module

public import NullPenrose.Uniformization.FGAffineRigidity

/-!
# Initial area and uniform exhaustion in physical sky labels

The oriented tangent determinant gives the sky change of variables for
the initial area. Every strip therefore has the same area radius, computed
on the original sheet. The aligned FG radii grow uniformly and their
angular Jacobians stay bounded. Compactness then forces all common affine
endpoints past every fixed time.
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

open Bondi.AngularMeasure

lemma measure_change {F : Diffeo} (h : F.Oriented) :
    MeasurePreserving F.φ (skyMeasure.withDensity
      (fun x => ENNReal.ofReal (h.measure (pt x)^2))) skyMeasure := by
  refine change_of_sky (fun x => (F.f_eq x).symm) F.diff
    ((h.measure_regular.continuous.comp continuous_pt).pow 2).measurable
    (fun _ => sq_nonneg _) ?_
  intro x
  obtain ⟨u,v,hf⟩ := CK.frame_at (pt_dot_self x)
  refine ⟨u,v,hf,?_⟩
  rw [h.measure_sq,F.jacobian_apply _ hf,F.f_eq]
  exact (triple_square (pt_dot_self (F.φ x))
    (F.tangent x u ((dotProduct_comm _ _).trans hf.hux))
    (F.tangent x v ((dotProduct_comm _ _).trans hf.hvx))).symm

lemma integral_change {F : Diffeo} (h : F.Oriented) (f : Sph → ℝ) :
    (∫ x, f x ∂skyMeasure) = ∫ x, h.measure (pt x)^2 * f (F.φ x) ∂skyMeasure := by
  have hm := measure_change h
  have he : Measurable (fun x => ENNReal.ofReal (h.measure (pt x)^2)) := ((h.measure_regular.continuous.comp continuous_pt).pow 2).measurable.ennreal_ofReal
  rw [← hm.integral_comp F.φ.measurableEmbedding,
    integral_withDensity_eq_integral_toReal_smul he (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

namespace Sheet

/-- Area radius of the initial section in the fixed generator labels. -/
def horizon (P : Sheet) : ℝ := Real.sqrt (∫ y, P.radius y 0 ^ 2 ∂skyMeasure)

lemma Restriction.horizon_eq {P : Sheet} {S : Physical} {F : Diffeo}
    (R : P.Restriction S F) (h : F.Oriented) : S.aC = P.horizon := by
  rw [horizon,integral_change h]
  have he (x : Sph) : h.measure (pt x)^2 * P.radius (F.φ x) 0 ^ 2 = Rest.initial S x ^ 2 := by
    have hs := R.area h x (s := 0) ⟨le_rfl,(time_pos _ _).le⟩
    rw [zero_div] at hs
    rw [← mul_pow,← hs]
    rfl
  simp_rw [he]
  rw [integral_initial_sq,Real.sqrt_sq S.aC_pos.le]

end Sheet

namespace Exhaustion

variable {A : Data} {B : A.Atlas} {a : ℝ} (D : Exhaustion B a) (O : Observer)
  (G : A.GeneratorFlow 1)

lemma lower_scale : ∀ᶠ n in atTop, ∀ x, 1/2 ≤ B.scale (D.z n) x := by
  obtain ⟨C,_,h⟩ := B.aligned
  have hz : Tendsto D.z atTop (𝓝 0) := D.wall_limit.mono_right nhdsWithin_le_nhds
  have h₁ : Tendsto (fun n => 1 - D.z n ^ 2 / 4) atTop (𝓝 1) := by
    simpa using ((hz.pow 2).div_const 4).const_sub 1
  have h₂ : Tendsto (fun n => C * D.z n ^ 3) atTop (𝓝 0) := by
    simpa using (hz.pow 3).const_mul C
  have hl := h₁.sub h₂
  rw [sub_zero] at hl
  filter_upwards [D.wall_limit.eventually h,hl.eventually
    (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn hd x
  change 1/2 ≤ 1 - D.z n ^ 2 / 4 - C * D.z n ^ 3 at hd
  linarith [(abs_le.mp (hn.1 x).2).1]

lemma terminal_growth (K : ℝ) :
    ∀ᶠ n in atTop, ∀ x, K < time (D.sheet n) x + intercept (D.sheet n) x := by
  have hp := A.length
  have hz := (tendsto_inv_nhdsGT_zero.comp D.wall_limit).atTop_mul_const
    (by positivity : 0 < A.L * (1/2))
  filter_upwards [D.lower_scale,hz.eventually (eventually_gt_atTop K),
    D.wall_limit.eventually (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))]
    with n hn hk hz' x
  have he := (D.endpoint n).radius x
  obtain ⟨w,hw⟩ := represents x
  rw [← hw,Observer.n,GraphCoframe.R_eq] at he
  rw [time,intercept,← hw,Observer.n]
  change _ < (D.sheet n).fitted.T (nVec w.1 w.2) + (D.sheet n).fitted.u (nVec w.1 w.2)
  rw [he,Data.Atlas.radius,div_eq_mul_inv,mul_comm]
  exact hk.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn x) hp.le)
    (inv_nonneg.mpr (le_of_lt hz')))

lemma raw_converges (h : B.AlignedJets) : Converges (D.rawLabels O G) (celestial O) := by
  have ht := G.converges (D.wall_limit.mono_right nhdsWithin_le_nhds)
  have hc := (Data.Atlas.converges h D.wall_limit D.chart).inverse
  have hh := ((Converges.const (celestial O)).comp ht).comp hc
  exact hh.congr (fun _ _ => rfl) (fun _ => rfl)

lemma raw_jacobian_bound (h : B.AlignedJets) :
    ∃ L > (0:ℝ), ∀ᶠ n in atTop, ∀ x, (D.rawLabels_oriented O G n).measure (pt x) ≤ L := by
  have hc : Continuous (fun x => (celestial O).jacobian (pt x)) :=
    continuous_iff_continuousAt.mpr (fun x =>
      ((celestial O).jacobian_regular x).continuousAt.comp continuous_pt.continuousAt)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Real.sqrt (|M|+1),by positivity,uniform_sky (fun x => ?_)⟩
  have hj := (D.raw_converges O G h).jacobian.value (l := atTop ×ˢ 𝓝 x)
    tendsto_fst tendsto_snd
  have hb := (le_abs_self _).trans ((show |(celestial O).jacobian (pt x)| ≤ M
    from hM x (mem_univ _)).trans (le_abs_self M))
  filter_upwards [hj.eventually (ge_mem_nhds (hb.trans_lt (lt_add_one _)))] with p hp
  rw [Diffeo.Oriented.measure_eq]
  exact Real.sqrt_le_sqrt hp

namespace OnSheet

variable {D O G} {P : Sheet} (H : D.OnSheet O G P)

def stop (n : ℕ) (x : Sph) := time (D.sheet n) x / (H n).scale (pt x)

lemma stop_pos (n : ℕ) (x : Sph) : 0 < H.stop n x :=
  div_pos (time_pos _ _) ((H n).positive x)

lemma last (n : ℕ) (x : Sph) :
    time (D.sheet n) x + intercept (D.sheet n) x =
      (D.rawLabels_oriented O G n).measure (pt x) * P.radius ((D.rawLabels O G n).φ x) (H.stop n x) :=
  (ray_last _ _).symm.trans ((H n).area _ x ⟨(time_pos _ _).le,le_rfl⟩)

/-- Every finite affine interval lies inside all sufficiently late strips,
uniformly in the generator. No geodesic escape rate is assumed. -/
theorem uniform_exhaustion (h : B.AlignedJets) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ x, T < H.stop n x := by
  obtain ⟨L,_,hL⟩ := D.raw_jacobian_bound O G h
  obtain ⟨M,hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0:ℝ)) (b := T))).exists_bound_of_continuousOn
    P.radius_cont.continuousOn
  filter_upwards [D.terminal_growth (L * |M|),hL] with n hn hκ x
  by_contra! ht
  have hu := hM ((D.rawLabels O G n).φ x,H.stop n x)
    ⟨mem_univ _,(H.stop_pos _ _).le,ht⟩
  rw [Real.norm_eq_abs] at hu
  have hb := hn x
  rw [H.last] at hb
  exact hb.not_ge ((mul_le_mul_of_nonneg_left ((abs_le.mp hu).2.trans (le_abs_self M))
    ((D.rawLabels_oriented O G n).measure_pos x).le).trans
      (mul_le_mul_of_nonneg_right (hκ x) (abs_nonneg _)))

end OnSheet
end Exhaustion
end Rest

end NullPenrose.Uniformization.FG
end
