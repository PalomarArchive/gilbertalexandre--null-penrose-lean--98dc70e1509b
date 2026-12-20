module

public import NullPenrose.Uniformization.BondiSmoothOrder

/-!
# Matter on a tilted luminosity graph

A null rotation preserves the cone discriminant up to the boost
weight. Applying positivity with both signs of the graph gradient
bounds the new mixed null component by the original two fluxes.
The resulting estimates give the fourth-order decay in the tilted
sky.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

open Luminosity Ambient Asymptotics

namespace Matter

def charge (B : End3) (u : V3) := B u ⬝ᵥ u

/-- The tilt is the graph gradient divided by the luminosity radius. -/
def incoming (B : End3) (r j e : ℝ) (J b : V3) :=
  e + (B b ⬝ᵥ J) / r + j * charge B b

def mixed (r j Φ : ℝ) (J b : V3) := Φ⁻¹ • (J + (2 * j * r) • b)

lemma rotate {B : End3} (h : ∀ u v, B u ⬝ᵥ v = B v ⬝ᵥ u)
    {r Φ : ℝ} (hr : 0 < r) (hΦ : 0 < Φ) (j e : ℝ) (J b : V3) :
    charge B (mixed r j Φ J b) - 4 * r^2 * (j / Φ^2 * incoming B r j e J b) =
      (charge B J - 4 * r^2 * (j * e)) / Φ^2 := by
  simp only [charge, mixed, incoming, map_smul, map_add, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h J b]
  field_simp
  ring

structure Cone (B : End3) (r j e : ℝ) (J : V3) : Prop where
  pos : 0 ≤ j
  incoming_nonneg : 0 ≤ e
  cone : charge B J ≤ 4 * r^2 * (j * e)

variable {B : End3} {r j e Φ : ℝ} {J b x : V3}

/-- The co-metric is positive definite on tangential covectors. -/
structure Positive (B : End3) (x : V3) : Prop where
  symm : ∀ u v, B u ⬝ᵥ v = B v ⬝ᵥ u
  strict : ∀ u : V3, u ⬝ᵥ x = 0 → u ≠ 0 → 0 < charge B u

lemma Positive.nonneg (h : Positive B x) (hu : b ⬝ᵥ x = 0) : 0 ≤ charge B b := by
  by_cases h₀ : b = 0
  · simp [charge, h₀]
  exact (h.strict b hu h₀).le

theorem Cone.transform (h : Cone B r j e J) (hp : Positive B x)
    (hJ : J ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0) (hr : 0 < r) (hΦ : 0 < Φ) :
    Cone B r (j / Φ^2) (incoming B r j e J b) (mixed r j Φ J b) ∧
      mixed r j Φ J b ⬝ᵥ x = 0 := by
  have ht : mixed r j Φ J b ⬝ᵥ x = 0 := by
    simp [mixed, smul_dotProduct, add_dotProduct, hJ, hb]
  have hc : charge B (mixed r j Φ J b) ≤ 4 * r^2 * (j / Φ^2 * incoming B r j e J b) := by
    rw [← sub_nonpos, rotate hp.symm hr hΦ]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.cone) (sq_nonneg _)
  refine ⟨⟨div_nonneg h.pos (sq_nonneg _), ?_, hc⟩, ht⟩
  rcases h.pos.eq_or_lt with he|hj
  · have h0 := h.cone
    rw [← he, zero_mul, mul_zero] at h0
    have hn : J = 0 := by_contra fun hz => (not_lt_of_ge h0) (hp.strict J hJ hz)
    simpa [incoming, hn, ← he] using h.incoming_nonneg
  have hn := (hp.nonneg ht).trans hc
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hn (by positivity))
    (by positivity)

theorem Cone.upper (h : Cone B r j e J) (hp : Positive B x)
    (hJ : J ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0) (hr : 0 < r) :
    incoming B r j e J b ≤ 2 * (e + j * charge B b) := by
  have hn : (-b) ⬝ᵥ x = 0 := by rw [neg_dotProduct, hb, neg_zero]
  have hi := (h.transform hp hJ hn hr zero_lt_one).1.incoming_nonneg
  simp only [incoming, charge, map_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    neg_div] at hi ⊢
  linarith

lemma positive_of_near {α : Exponent} [S : FunctionScale α] {A : M}
    (ha : Covariant A) (hs : ‖A-round‖ ≤ 1/24) (y : Sph) :
    Positive (mat (cofactor A) y) (pt y) := by
  refine ⟨(cofactor_covariant ha).symm y, fun u hu hn => ?_⟩
  let v := WithLp.toLp 2 u
  have hv : v ≠ (0:Fit.E3) := fun h => hn (congrArg WithLp.ofLp h)
  have htan : inner ℝ (y:Fit.E3) v = 0 := by
    rw [inner_eq_coordinates, dotProduct_comm]
    exact hu
  exact lt_of_lt_of_le (by positivity) (dualSquare_comparable hs htan).1

lemma decay_mono {f g : ℝ → ℝ} {n : ℕ} (hf : Decays n f)
    (h : ∀ᶠ r in atTop, 0 ≤ g r ∧ g r ≤ f r) : Decays n g := by
  refine IsBigO.trans (IsBigO.of_bound' ?_) hf
  filter_upwards [h, eventually_gt_atTop 0] with r hr hp
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.le _) hr.1),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.le _) (hr.1.trans hr.2))]
  exact mul_le_mul_of_nonneg_left hr.2 (pow_nonneg hp.le _)

lemma decay_bound {e j q : ℝ → ℝ}
    (he : Decays 4 e) (hj : Decays 4 j) {c : ℝ} (hq : Tendsto q atTop (𝓝 c)) :
    Decays 4 (fun r => 2 * (e r + j r * q r)) := by
  have hi := IsBigO.mul hj (hq.isBigO_one ℝ)
  simp only [one_mul] at hi
  refine ((IsBigO.add he hi).const_mul_left 2).congr (fun r => ?_) (fun _ => rfl)
  ring

lemma decay_scale {n : ℕ} {f : ℝ → ℝ} (h : Decays n f) {c : ℝ}
    (hc : 0 < c) (d : ℝ) : Decays n (fun t => d * f (t / c)) := by
  have ht : Tendsto (fun t => t / c) atTop atTop := tendsto_id.atTop_div_const hc
  refine ((IsBigO.comp_tendsto h ht).const_mul_left (d * c^n)).congr
    (fun t => ?_) (fun _ => rfl)
  simp only [Function.comp_apply, div_pow]
  field_simp

variable (X : Fields) (p : Ex) (y : Sph)

def dualMetric (r : ℝ) :=
  @Sky.mat (Sobolev.alpha p) (Sobolev.scale p)
    (@cofactor (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r)) y

def covector (r : ℝ) : V3 := fun i => (X.J i).atPoint r y

def flux (b : V3) (r : ℝ) :=
  incoming (dualMetric X p y r) r (X.j.atPoint r y) (X.e.atPoint r y) (covector X y r) b

variable {X p} {a : ℝ} (h : X.Solves p a)
include h

theorem original :
    ∀ᶠ r in atTop, Positive (dualMetric X p y r) (pt y) ∧
      Cone (dualMetric X p y r) r (X.j.atPoint r y) (X.e.atPoint r y) (covector X y r) ∧
      covector X y r ⬝ᵥ pt y = 0 := by
  let s := Sobolev.scale p
  obtain ⟨R,hR,hs⟩ := h.exterior
  filter_upwards [eventually_ge_atTop R] with r hr
  have ha := hR.trans_le hr
  refine ⟨positive_of_near (h.covariant ha) (hs r hr) y,
    ⟨h.outgoing r ha y, h.incoming r ha y, ?_⟩, ?_⟩
  · have hc := h.cone r ha y
    rw [X.square_eq p (h.J_tangent ha)] at hc
    exact hc
  · rw [dotProduct_comm]
    exact h.mixed r ha y

lemma flux_decay (Y : Smooth.Orders X) (O : Observer) :
    Decays 4 (flux X p y (-O.b (pt y))) := by
  let b := -O.b (pt y)
  have hb : b ⬝ᵥ pt y = 0 := by rw [show b = -O.b (pt y) from rfl, neg_dotProduct, O.btan (pt_dot_self y), neg_zero]
  have hq : Tendsto (fun r => charge (dualMetric X p y r) b) atTop (𝓝 (b ⬝ᵥ b)) := by
    have hc := correction.continuous.continuousAt.tendsto.comp
      (unscale (Y.metric y))
    rw [map_zero] at hc
    have ht := (tendsto_const_nhds (x := b)).sub (tendsto_eval hc b)
    rw [zero_apply, sub_zero] at ht
    refine (tendsto_dot ht (tendsto_const_nhds (x := b))).congr fun r => ?_
    let s := Sobolev.scale p
    have he := reciprocal_metric (A := X.g.sky p r) (x := y) (Smooth.deviation_eq X p r y)
      ((dotProduct_comm _ _).trans hb)
    exact congrArg (· ⬝ᵥ b) he
  refine decay_mono (decay_bound (Y.matter_in y) (Y.matter_out y) hq) ?_
  filter_upwards [original y h, eventually_gt_atTop 0] with r hr hp
  exact ⟨(hr.2.1.transform hr.1 hr.2.2 hb hp zero_lt_one).1.incoming_nonneg,
    hr.2.1.upper hr.1 hr.2.2 hb hp⟩

variable (X p)
omit h

def boostedOut (O : Observer) (t : ℝ) :=
  X.j.atPoint (level O t (pt y)) y / factor O y ^ 2

def boostedIn (O : Observer) (t : ℝ) :=
  flux X p y (-O.b (pt y)) (level O t (pt y))

def boostedMixed (O : Observer) (t : ℝ) :=
  let r := level O t (pt y)
  mixed r (X.j.atPoint r y) (factor O y) (covector X y r) (-O.b (pt y))

variable {X p}
include h

theorem boosted_cone (O : Observer) :
    ∀ᶠ t in atTop, Cone (dualMetric X p y (level O t (pt y))) (level O t (pt y))
      (boostedOut X y O t) (boostedIn X p y O t) (boostedMixed X y O t) ∧
        boostedMixed X y O t ⬝ᵥ pt y = 0 := by
  filter_upwards [(level_tendsto O (pt y)).eventually (original y h),
    eventually_gt_atTop 0] with t ht h₀
  exact ht.2.1.transform ht.1 ht.2.2 (show (-O.b (pt y)) ⬝ᵥ pt y = 0 by
    rw [neg_dotProduct, O.btan (pt_dot_self y), neg_zero])
    (level_positive O h₀ _) (factor_positive O y)

theorem boosted_decay (Y : Smooth.Orders X) (O : Observer) :
    Decays 4 (boostedOut X y O) ∧ Decays 4 (boostedIn X p y O) := by
  constructor
  · unfold boostedOut
    simpa only [level, factor, div_eq_inv_mul] using
      decay_scale (Y.matter_out y) (factor_positive O y) (factor O y ^ 2)⁻¹
  · unfold boostedIn
    simpa only [level, factor, one_mul] using
      decay_scale (flux_decay y h Y O) (factor_positive O y) 1

theorem mixed_decay (Y : Smooth.Orders X) (O : Observer) :
    Decays 3 (fun t => ‖CK.lift (boostedMixed X y O t)‖) := by
  let s := Sobolev.scale p
  obtain ⟨R,_,hs⟩ := h.exterior
  obtain ⟨hj,he⟩ := boosted_decay y h Y O
  have hb := IsBigO.mul hj he
  obtain ⟨M,hM,hb⟩ := hb.exists_pos
  let c := factor O y
  have hc : 0 < c := factor_positive O y
  refine IsBigO.of_bound (sqrt (8 * M / c^2)) ?_
  filter_upwards [boosted_cone y h O, hb.bound, (level_tendsto O (pt y)).eventually
    (eventually_ge_atTop R)] with t ht hm hr
  let u := CK.lift (boostedMixed X y O t)
  have htan : inner ℝ (y:Fit.E3) u = 0 := by
    rw [inner_eq_coordinates, dotProduct_comm]
    exact ht.2
  have hq : ‖u‖^2 / 2 ≤ 4 * (t/c)^2 * (boostedOut X y O t * boostedIn X p y O t) :=
    (dualSquare_comparable (hs _ hr) htan).1.trans ht.1.cone
  simp only [norm_one, mul_one, Real.norm_eq_abs] at hm ⊢
  have hi := (le_abs_self _).trans hm
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt (by positivity)]
  change (t^3 * ‖u‖)^2 ≤ _
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*t^6 by positivity)
  refine hh.trans_eq' (by ring) |>.trans ?_
  rw [div_pow]
  field_simp
  linarith

end Matter

end Rest

end NullPenrose.Uniformization.Bondi
