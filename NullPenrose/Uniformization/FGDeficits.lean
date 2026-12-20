module

public import NullPenrose.Uniformization.FGFinite
public import NullPenrose.Uniformization.AdSAveragedEquality

/-!
# Finite estimates for the AdS rigidity argument

The terminal slope is normalized to one. Hence r(s) − s is trapped
between the initial radius and the terminal intercept. The supporting
line of the cubic at the common area radius controls the square of the
intercept error and the whole optical delay. The physical balance
controls the nonnegative connection, pressure and matter costs.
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

variable (S : Physical) (x : Sph)

/-- Initial area radius along a generator. -/
def initial (S : Physical) (x : Sph) : ℝ := Real.sqrt (S.q (0,pt x))
def time (S : Physical) (x : Sph) : ℝ := S.T (pt x)
def intercept (S : Physical) (x : Sph) : ℝ := S.u (pt x)
def price (S : Physical) (x : Sph) : ℝ := S.ambientPrice (pt x)
def volumePrice (S : Physical) (x : Sph) : ℝ := S.volumeDensity (pt x)

/-- The connection and matter integrand on the physical segment. -/
def rate (S : Physical) (x : Sph) (s : ℝ) : ℝ :=
  S.density S.W.uncurry S.e.uncurry (s,pt x)

/-- Contributions above the intercept, including the initial transverse
pressure and the connection cost of the appended round tail. -/
def excess (S : Physical) (x : Sph) : ℝ := price S x - intercept S x

/-- Quantity controlled by the cubic remainder in the cosmological term. -/
def gap (a : ℝ) (S : Physical) (x : Sph) : ℝ :=
  (intercept S x - a)^2 + (intercept S x ^ 2 - initial S x ^ 2)

lemma initial_pos : 0 < initial S x := Real.sqrt_pos.mpr (S.q_pos _)
lemma initial_sq : initial S x ^ 2 = S.q (0,pt x) := Real.sq_sqrt (S.q_pos _).le
lemma initial_cont : Continuous (initial S) :=
  (S.q_C2.continuous.comp (continuous_const.prodMk continuous_pt)).sqrt
lemma intercept_cont : Continuous (intercept S) := S.delay.continuous.comp continuous_pt
lemma price_cont : Continuous (price S) := S.price_cont.comp continuous_pt
lemma volumePrice_cont : Continuous (volumePrice S) := S.volume_cont.comp continuous_pt
lemma excess_cont : Continuous (excess S) := (price_cont S).sub (intercept_cont S)
lemma gap_cont (a : ℝ) : Continuous (gap a S) :=
  (((intercept_cont S).sub continuous_const).pow 2).add
    (((intercept_cont S).pow 2).sub ((initial_cont S).pow 2))
lemma rate_cont : Continuous (rate S x) :=
  (S.density_cont S.hW.continuous S.he).comp (continuous_id.prodMk continuous_const)

lemma represents (x : Sph) : ∃ w, Observer.n w = pt x := by
  obtain ⟨θ,φ,h⟩ := exists_nVec_eq (pt_dot_self x)
  exact ⟨(θ,φ),h⟩

lemma initial_eq {w : ℝ × ℝ} (h : Observer.n w = pt x) :
    initial S x = (S.X w).r 0 := by
  rw [initial,← h]
  change Real.sqrt (S.q (0,nVec w.1 w.2)) = _
  rw [S.q_eq w ⟨le_rfl,(S.X w).hT.le⟩,Real.sqrt_sq ((S.X w).r_pos le_rfl).le]

lemma time_pos : 0 < time S x := by
  obtain ⟨w,h⟩ := represents x
  rw [time,← h]
  exact (S.graph w) ▸ (S.X w).hT

lemma initial_le : initial S x ≤ intercept S x := by
  obtain ⟨w,h⟩ := represents x
  rw [initial_eq S x h,intercept,← h]
  exact (radius_le_intercept _).trans_eq (S.radius w)

lemma intercept_pos : 0 < intercept S x := (initial_pos S x).trans_le (initial_le S x)

lemma trapped {w : ℝ × ℝ} (h : Observer.n w = pt x) {s : ℝ} (hs : s ∈ Icc 0 (S.X w).T) :
    initial S x ≤ (S.X w).r s - s ∧ (S.X w).r s - s ≤ intercept S x := by
  rw [initial_eq S x h,intercept,← h]
  have hm := monotone_excess (S.X w)
  have ht := (S.X w).hT.le
  have h₁ := hm ⟨le_rfl,ht⟩ hs hs.1
  have h₂ := hm hs ⟨ht,le_rfl⟩ hs.2
  refine ⟨by simpa using h₁,?_⟩
  exact (show _ ≤ (S.X w).u by simpa [(S.X w).r_tail le_rfl] using h₂).trans_eq (S.radius w)

lemma gap_ge (a : ℝ) (y : ℝ) (hy : initial S x ≤ y) (hy' : y ≤ intercept S x) :
    (y-a)^2 ≤ 2 * gap a S x := by
  have h := initial_pos S x
  unfold gap
  nlinarith [sq_nonneg (2*y-intercept S x-a),sq_nonneg (2*intercept S x-y-a),
    mul_nonneg (sub_nonneg.mpr hy') h.le, mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hy),
    mul_self_le_mul_self h.le hy]

lemma gap_intercept (a : ℝ) : (intercept S x - a)^2 ≤ gap a S x :=
  le_add_of_nonneg_right (sub_nonneg.mpr
    (pow_le_pow_left₀ (initial_pos S x).le (initial_le S x) _))

lemma gap_nonneg (a : ℝ) : 0 ≤ gap a S x :=
  (sq_nonneg _).trans (gap_intercept S x a)

lemma rate_nonneg {s : ℝ} (hs : s ∈ Icc 0 (time S x)) : 0 ≤ rate S x s := by
  obtain ⟨w,h⟩ := represents x
  have ht : s ∈ Icc 0 (S.X w).T := by rw [S.graph]; simpa only [time,← h,Observer.n] using hs
  have he := (S.cone w s ht).1
  rw [rate,← h]
  change 0 ≤ S.density _ _ (s,nVec w.1 w.2)
  rw [← S.cost_ambient w ht,Physical.cost]
  exact add_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) he)

lemma tail_nonneg : 0 ≤ S.ambientOuter (pt x) := by
  let v := tproj (pt x) (S.outerTrace (pt x))
  let w := tgrad S.u (pt x)
  let r := S.capRadius (pt x)
  have hr : 0 < r := S.cap_pos _
  change 0 ≤ (r * (v ⬝ᵥ v) - v ⬝ᵥ w + w ⬝ᵥ w / r) / 3
  refine div_nonneg ?_ (by norm_num)
  apply nonneg_of_mul_nonneg_right _ hr
  have h₁ : 0 ≤ (r • v - w) ⬝ᵥ (r • v - w) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h₂ : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h₃ : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm w v] at h₁
  field_simp
  nlinarith [mul_nonneg (sq_nonneg r) h₂]

lemma excess_lower {t : ℝ} (ht : t ∈ Icc 0 (time S x)) :
    initial S x ^ 2 * S.p (pt x) + (∫ s in (0:ℝ)..t, rate S x s) ≤ excess S x := by
  have h := intervalIntegral.integral_mono_interval (μ := volume) (f := rate S x)
    le_rfl ht.1 ht.2 (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      rate_nonneg S x (Ioc_subset_Icc_self hs)) ((rate_cont S x).intervalIntegrable 0 _)
  rw [excess,price,Physical.ambientPrice,intercept,initial_sq]
  change _ ≤ S.u (pt x) + S.q (0,pt x) * S.p (pt x) +
    ((∫ s in (0:ℝ)..time S x, rate S x s) + S.ambientOuter (pt x)) - _
  linarith [tail_nonneg S x]

lemma pressure_lower : initial S x ^ 2 * S.p (pt x) ≤ excess S x := by
  simpa using excess_lower S x ⟨le_rfl,(time_pos S x).le⟩

lemma excess_nonneg : 0 ≤ excess S x :=
  (mul_nonneg (sq_nonneg _) (S.hp _ (pt_dot_self x))).trans (pressure_lower S x)

lemma integral_rate_le {t : ℝ} (ht : t ∈ Icc 0 (time S x)) :
    (∫ s in (0:ℝ)..t, rate S x s) ≤ excess S x :=
  (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (S.hp _ (pt_dot_self x)))).trans
    (excess_lower S x ht)

/-- The cubic term is part of the actual cosmological volume correction. -/
lemma volume_lower : intercept S x ^ 3 ≤ volumePrice S x := by
  obtain ⟨w,h⟩ := represents x
  let D := datum S.fitted_smooth 0
  rw [volumePrice,intercept,← h,← S.datum_volume w 0]
  change D.u w.1 w.2 ^ 3 ≤ D.u w.1 w.2 ^ 3 + 3 * D.Cc w.1 w.2
  refine le_add_of_nonneg_right (mul_nonneg (by norm_num) ?_)
  exact intervalIntegral.integral_nonneg (D.hTpos _ _).le fun s hs =>
    sub_nonneg.mpr ((observed S.fitted_smooth 0).radius_le w.1 w.2 s hs)

lemma gap_lower {a : ℝ} (ha : 0 < a) :
    a / 2 * gap a S x ≤
      volumePrice S x + a ^ 3 / 2 - (3*a/2) * initial S x ^ 2 := by
  have hi := (initial_pos S x).le
  have hm := pow_le_pow_left₀ hi (initial_le S x) 2
  unfold gap
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hm),
    mul_nonneg (intercept_pos S x).le (sq_nonneg (intercept S x - a)),volume_lower S x]

lemma compact_integrable {f : Sph → ℝ} (hf : Continuous f) : Integrable f skyMeasure :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma integral_initial_sq : ∫ y, initial S y ^ 2 ∂skyMeasure = S.aC ^ 2 := by
  rw [integral_skyMeasure (f := fun y => initial S y ^ 2) ((initial_cont S).pow 2).aestronglyMeasurable,S.area_eq,
    Real.sq_sqrt (integral_nonneg fun _ => (S.q_pos _).le)]
  simp_rw [initial_sq,pt_skyPt]
  rfl

lemma integral_price : ∫ x, price S x ∂skyMeasure = S.Estar2 := by
  rw [integral_skyMeasure (price_cont S).aestronglyMeasurable,Physical.Estar2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change price S (skyPt w) = S.rayEnergy w
  rw [price,pt_skyPt]
  exact S.ambient_price_eq w

lemma integral_total (ν : ℝ) :
    (∫ x, price S x ∂skyMeasure) + ν * (∫ x, volumePrice S x ∂skyMeasure) =
      2 * S.fitted.fixedEnergy ν := by
  rw [S.fixed_generator,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← integral_const_mul,← integral_add (compact_integrable (price_cont S))
      ((compact_integrable (volumePrice_cont S)).const_mul _)]
  have h : Continuous (fun x => price S x + ν * volumePrice S x) :=
    (price_cont S).add (continuous_const.mul (volumePrice_cont S))
  rw [integral_skyMeasure h.aestronglyMeasurable]
  simp_rw [price,volumePrice,pt_skyPt]
  rfl

theorem volume_surplus {a : ℝ} (ha : 0 < a) (hs : S.aC = a) :
    a / 2 * (∫ x, gap a S x ∂skyMeasure) + a ^ 3 ≤ ∫ x, volumePrice S x ∂skyMeasure := by
  have hi : Integrable (fun x => initial S x ^ 2) skyMeasure :=
    compact_integrable ((initial_cont S).pow 2)
  have hv := compact_integrable (volumePrice_cont S)
  have hg := compact_integrable (gap_cont S a)
  have hv' : Integrable (fun y => volumePrice S y + a^3/2) skyMeasure := hv.add (integrable_const _)
  have h := integral_mono (hg.const_mul (a/2))
    ((hv.add (integrable_const (a^3/2))).sub (hi.const_mul (3*a/2)))
    (fun y => gap_lower S y ha)
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_const_mul,integral_sub hv' (hi.const_mul (3*a/2)),
    integral_add hv (integrable_const _),integral_const_mul,integral_initial_sq,hs,
    integral_const,probReal_univ,one_smul] at h
  linarith

/-- Gap in the doubled physical energy. -/
def deficit (a ν : ℝ) (S : Physical) : ℝ :=
  2 * S.fitted.fixedEnergy ν - 2 * mν ν a

theorem gap_bound {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) (hs : S.aC = a) :
    (∫ x, gap a S x ∂skyMeasure) ≤ deficit a ν S / (ν*a/2) := by
  have h := mul_le_mul_of_nonneg_left (volume_surplus S ha hs) hν.le
  have hg : a ≤ S.Estar2 := hs ▸ S.energy_ge
  rw [← integral_price] at hg
  have he := integral_total S ν
  rw [le_div_iff₀ (by positivity)]
  unfold deficit mν
  linarith

lemma average_gap {a : ℝ} :
    ((∫ x, intercept S x ∂skyMeasure) - a)^2 ≤ ∫ x, gap a S x ∂skyMeasure := by
  let d := (∫ x, intercept S x ∂skyMeasure) - a
  have hu : Integrable (fun x => intercept S x - a) skyMeasure :=
    (compact_integrable (intercept_cont S)).sub (integrable_const _)
  have h := integral_mono
    ((hu.const_mul (2*d)).sub (integrable_const (d^2)))
    (compact_integrable (gap_cont S a)) (fun y =>
      (show 2*d*(intercept S y - a) - d^2 ≤ (intercept S y - a)^2 by
        nlinarith [sq_nonneg (intercept S y - a - d)]).trans (gap_intercept S y a))
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hu.const_mul (2*d)) (integrable_const (d^2)),integral_const_mul,
    integral_sub (compact_integrable (intercept_cont S)) (integrable_const _),
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at h
  unfold d at h
  linarith

/-- Bound for the pressure, connection and matter terms. -/
theorem excess_bound {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) (hs : S.aC = a) :
    (∫ x, excess S x ∂skyMeasure) ≤
      deficit a ν S + Real.sqrt (deficit a ν S / (ν*a/2)) := by
  have hsq := (average_gap S (a := a)).trans (gap_bound S ha hν hs)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  have hgap : 0 ≤ ∫ x, gap a S x ∂skyMeasure := integral_nonneg fun y => gap_nonneg S y a
  have h := mul_le_mul_of_nonneg_left (volume_surplus S ha hs) hν.le
  have hv := mul_nonneg hν.le (mul_nonneg (half_pos ha).le hgap)
  have he := integral_total S ν
  unfold excess deficit mν
  rw [integral_sub (compact_integrable (price_cont S)) (compact_integrable (intercept_cont S))]
  unfold deficit mν at hsqrt
  linarith [(abs_le.mp hsqrt).1]

def error (a : ℝ) (S : Physical) (x : Sph) : ℝ := gap a S x + excess S x
lemma error_nonneg (a : ℝ) : 0 ≤ error a S x := add_nonneg (gap_nonneg S x _) (excess_nonneg S x)
lemma error_cont (a : ℝ) : Continuous (error a S) := (gap_cont S a).add (excess_cont S)

theorem total_error {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) (hs : S.aC = a) :
    (∫ x, error a S x ∂skyMeasure) ≤ deficit a ν S / (ν*a/2) +
      (deficit a ν S + Real.sqrt (deficit a ν S / (ν*a/2))) := by
  unfold error
  rw [integral_add (compact_integrable (gap_cont S a)) (compact_integrable (excess_cont S))]
  exact add_le_add (gap_bound S ha hν hs) (excess_bound S ha hν hs)

end Rest

end NullPenrose.Uniformization.FG
end
