module

public import NullPenrose.Uniformization.FGMaxwellBalance

/-!
Equality forces the Coulomb energy density on the whole infinite sheet. The argument
passes to finite subintervals of each affine ray, isolates the reduced matter cost,
uses the Maxwell lower bound to eliminate torsion, then recovers every angular point
by full support of normalized round measure.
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


namespace BoundaryMaxwell
open NullPenrose.ChargedPenrose Coulomb

namespace Series
variable {Y : ℕ → Physical} {a ν Q : ℝ} {C : Clock Y} (G : Gauge C)
    (h : C.Affine a) (ha : 0 < a) (L : Series Y a ν Q)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {x : Sph}
    (hx : Tendsto (fun i => remainder (Y (k i)) (L.field (k i)) a x) atTop (𝓝 0))

include h ha L hk hx

lemma field_limit :
    Tendsto (fun i => total (Y (k i)) (L.field (k i)) x) atTop (𝓝 (Q^2)) := by
  let H := fun n => total (Y n) (L.field n) x
  have hu := (intercept_limit h x).comp hk
  have hf : Tendsto (fun i => Real.sqrt (H (k i)) - Q / a * intercept (Y (k i)) x)
      atTop (𝓝 0) := by
    have ht := hx.mul hu
    rw [zero_mul] at ht
    apply squeeze_square zero_lt_one ht
    filter_upwards with i
    have hp := pressure_and_field (h.saturated (k i)) (L.equations (k i)) ha x
    rw [L.charge] at hp
    rw [one_mul]
    exact (div_le_iff₀ (Rest.intercept_pos _ _)).mp
      ((le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) ((Y _).hp _ (pt_dot_self x)))).trans hp)
  have hz := (hf.add (hu.const_mul (Q/a))).pow 2
  rw [zero_add,div_mul_cancel₀ _ ha.ne'] at hz
  refine hz.congr fun i => ?_
  change (_ - _ + Q / a * intercept (Y (k i)) x)^2 = _
  rw [sub_add_cancel,Real.sq_sqrt (total_nonnegative _)]

lemma pressure_limit : Tendsto (fun i => (Y (k i)).p (pt x)) atTop (𝓝 0) := by
  have hi : Tendsto (fun i => initial (Y (k i)) x) atTop (𝓝 a) := by
    simp only [h.initial_affine]
    simpa using ((C.measure_limit x).comp hk).mul_const a
  have ht := hx.div (hi.pow 2) (by positivity)
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => (Y _).hp _ (pt_dot_self x)) (fun i => ?_)
  have hp := pressure_and_field (h.saturated (k i)) (L.equations (k i)) ha x
  exact (le_div_iff₀ (sq_pos_of_pos (initial_pos _ _))).mpr
    ((mul_comm _ _).trans_le ((le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
      (Rest.intercept_pos _ _).le)).trans hp))

include G

lemma pressure_zero : G.p₀ x = 0 :=
  tendsto_nhds_unique ((G.pressure_limit h x).comp hk) (pressure_limit h ha L hk hx)

variable (hT : Tendsto (fun n => time (Y n) x) atTop atTop)
include hT

lemma reduced_limit (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun i => reduced (Y (k i)) (L.field (k i)) x s) atTop
      (𝓝 (G.cost a x s - Q^2/(s+a)^2)) := by
  have hr := (G.rate_limit h ha x hT hs).comp hk
  have hu := ((intercept_limit h x).comp hk).const_add s
  exact hr.sub ((field_limit h ha L hk hx).div (hu.pow 2) (by positivity))

lemma cost_eq (t : ℝ) (ht : 0 ≤ t) : G.cost a x t = Q^2/(t+a)^2 := by
  let T := t+1
  let f := fun s => G.cost a x s - Q^2/(s+a)^2
  let F := fun i => reduced (Y (k i)) (L.field (k i)) x
  have hpos : 0 < T := by unfold T; positivity
  have hlarge : ∀ᶠ i in atTop, T ≤ time (Y (k i)) x :=
    (hT.comp hk).eventually (eventually_ge_atTop _)
  have hp : ∀ᶠ i in atTop, ∀ s ∈ Icc 0 T, 0 ≤ F i s := by
    filter_upwards [hlarge] with i hi s hs
    exact reduced_nonnegative (h.saturated _) (L.equations _) x ⟨hs.1,hs.2.trans hi⟩
  have hi : Tendsto (fun i => ∫ s in (0:ℝ)..T, F i s) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx ?_ ?_
    · exact hp.mono fun _ h₀ => intervalIntegral.integral_nonneg hpos.le h₀
    · exact hlarge.mono fun _ hi => integrated (h.saturated _) (L.equations _) ha x ⟨hpos.le,hi⟩
  have he := ENNReal.tendsto_ofReal hi
  rw [ENNReal.ofReal_zero] at he
  have hm : TendstoInMeasure (volume.restrict (Icc 0 T)) F atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine he.congr' ?_
    filter_upwards [hp] with i hi
    have hint : IntegrableOn (F i) (Icc 0 T) :=
      ((reduced_cont x).mono Icc_subset_Ici_self).integrableOn_Icc
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      intervalIntegral.integral_of_le hpos.le,setIntegral_congr_set Ioc_ae_eq_Icc]
    have h₀ : 0 ≤ᵐ[volume.restrict (Icc 0 T)] F i :=
      ae_restrict_of_forall_mem measurableSet_Icc hi
    rw [ofReal_integral_eq_lintegral_ofReal hint h₀]
    refine lintegral_congr_ae ?_
    filter_upwards [h₀] with s hs
    rw [← ofReal_norm,Real.norm_of_nonneg hs]
  obtain ⟨u,hu,hu'⟩ := hm.exists_seq_tendsto_ae
  have hf : f =ᵐ[volume.restrict (Icc 0 T)] (fun _ => 0) := by
    filter_upwards [hu',ae_restrict_mem measurableSet_Icc] with s hs hs'
    exact tendsto_nhds_unique ((reduced_limit G h ha L hk hx hT s hs'.1).comp hu.tendsto_atTop) hs
  have hc : ContinuousOn f (Ici 0) :=
    (G.cost_cont ha x).sub
      (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
        fun _ hs => (sq_pos_of_pos (add_pos_of_nonneg_of_pos hs ha)).ne')
  exact sub_eq_zero.mp (Measure.eqOn_Icc_of_ae_eq volume hpos.ne hf
    (hc.mono Icc_subset_Ici_self) continuousOn_const
    (show t ∈ Icc 0 T from ⟨ht,le_add_of_nonneg_right zero_le_one⟩))

lemma matter_lower (s : ℝ) (hs : 0 ≤ s) : Q^2/(s+a)^4 ≤ G.e x s := by
  have hu := ((intercept_limit h x).comp hk).const_add s
  refine le_of_tendsto_of_tendsto
    ((field_limit h ha L hk hx).div (hu.pow 4) (by positivity))
    ((G.matter_limit h x hT hs).comp hk) ?_
  filter_upwards [(hT.comp hk).eventually (eventually_ge_atTop s)] with i hi
  exact matter_bound (h.saturated _) (L.equations _) x ⟨hs,hi⟩

lemma on_ray : G.p₀ x = 0 ∧ G.w₀ x = 0 ∧ ∀ s, 0 ≤ s → G.e x s = Q^2/(s+a)^4 := by
  have he₀ := matter_lower G h ha L hk hx hT 0 le_rfl
  have hw : G.w₀ x = 0 := by
    have hz := cost_eq G h ha L hk hx hT 0 le_rfl
    simp only [Gauge.cost,zero_add,inv_smul_smul₀ (pow_ne_zero 2 ha.ne')] at hz he₀
    have hb := mul_le_mul_of_nonneg_left he₀ (sq_nonneg a)
    rw [show a^2*(Q^2/a^4)=Q^2/a^2 by field_simp] at hb
    apply dotProduct_self_eq_zero.mp
    exact le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  refine ⟨pressure_zero G h ha L hk hx,hw,?_⟩
  intro s hs
  have hz := cost_eq G h ha L hk hx hT s hs
  simp only [Gauge.cost,hw,smul_zero,zero_dotProduct,zero_add] at hz
  apply mul_left_cancel₀ (sq_pos_of_pos (add_pos_of_nonneg_of_pos hs ha)).ne'
  rw [hz]
  field_simp

end Series

variable {Y : ℕ → Physical} {a ν Q : ℝ} {C : Clock Y} (G : Gauge C)

structure Spherical (a Q : ℝ) : Prop where
  affine : C.Affine a
  pressure : ∀ x, G.p₀ x = 0
  torsion : ∀ x, G.w₀ x = 0
  energy : ∀ x s, 0 ≤ s → G.e x s = Q^2/(s+a)^4

theorem spherical (h : C.Affine a) (ha : 0 < a)
    (hcap : ∀ x, Tendsto (fun n => time (Y n) x + intercept (Y n) x) atTop atTop)
    (L : Series Y a ν Q) (hν : 0 ≤ ν) (hl : Tendsto L.costAt atTop (𝓝 (mCharged ν Q a))) :
    Spherical G a Q := by
  let _ := round_sky_full_support
  obtain ⟨k,hk,hg⟩ := Series.subsequence G h ha L hν hl
  have hh : ∀ᵐ x ∂skyMeasure, G.p₀ x = 0 ∧ G.w₀ x = 0 ∧
      ∀ s, 0 ≤ s → G.e x s = Q^2/(s+a)^4 :=
    hg.mono fun x hx => Series.on_ray G h ha L hk.tendsto_atTop hx (h.time_limit x (hcap x))
  refine ⟨h,fun x => ?_,fun x => ?_,fun x s hs => ?_⟩
  · exact congrFun (Measure.eq_of_ae_eq
      (show G.p₀ =ᵐ[skyMeasure] (fun _ => 0) from hh.mono fun _ h => h.1)
      G.p_cont continuous_const) x
  · exact congrFun (Measure.eq_of_ae_eq
      (show G.w₀ =ᵐ[skyMeasure] (fun _ => 0) from hh.mono fun _ h => h.2.1)
      G.w_cont continuous_const) x
  · exact congrFun (Measure.eq_of_ae_eq
      (show (fun y => G.e y s) =ᵐ[skyMeasure] (fun _ => Q^2/(s+a)^4) from hh.mono fun _ h => h.2.2 s hs)
      (G.e_cont.uncurry_right s) continuous_const) x

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
