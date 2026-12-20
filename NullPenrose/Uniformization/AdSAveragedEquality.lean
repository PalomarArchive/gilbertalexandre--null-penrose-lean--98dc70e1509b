module

public import NullPenrose.Uniformization.BondiAndAdSLimits
public import NullPenrose.Potential.SphericalPotential

/-!
# From the averaged AdS bound to equality on every generator

Compare each moving cut with a fixed affine level before taking the limit. In
fixed rest-sky labels the density of the finite sky is `κ⁻²`, and the delay
is `κ (v(S) - S v'(S))`. Their product in the cubic term leaves just one
power of `κ`. No pointwise limit of a deficit on the moving cuts is needed.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Real Set MeasureTheory Filter Topology
open NullPenrose.FiniteInequality

variable {Ω : Type*}

section Cube

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsOpenPosMeasure]

/-- The sharp power-mean step with a larger profile `w ≥ u`. Its equality
case uses the remainder `(u-a)²(u+a/2)` in the supporting-line inequality. -/
theorem cubic_profile_rigidity {a : ℝ} (ha : 0 < a) {u w : Ω → ℝ}
    (hu : Continuous u) (hw : Continuous w) (h0 : ∀ x, 0 ≤ u x) (huw : ∀ x, u x ≤ w x)
    (harea : ∫ x, u x ^ 2 ∂P = a ^ 2) (hcube : ∫ x, w x ^ 3 ∂P ≤ a ^ 3) :
    ∀ x, u x = a ∧ w x = a := by
  let D : Ω → ℝ := fun x => w x ^ 3 - 3 * a / 2 * u x ^ 2 + a ^ 3 / 2
  have hD : Continuous D := by unfold D; fun_prop
  have hid (x : Ω) :
      D x = (w x ^ 3 - u x ^ 3) + (u x - a) ^ 2 * (u x + a / 2) := by
    unfold D; ring
  have h1 (x : Ω) := sub_nonneg.mpr (pow_le_pow_left₀ (h0 x) (huw x) 3)
  have hp (x : Ω) : 0 < u x + a / 2 := add_pos_of_nonneg_of_pos (h0 x) (half_pos ha)
  have h2 (x : Ω) := mul_nonneg (sq_nonneg (u x - a)) (hp x).le
  have hnn (x : Ω) : 0 ≤ D x := by rw [hid]; exact add_nonneg (h1 x) (h2 x)
  have iw : Integrable (fun x => w x ^ 3) P :=
    (hw.pow 3).integrable_of_hasCompactSupport (.of_compactSpace _)
  have iu : Integrable (fun x => 3 * a / 2 * u x ^ 2) P :=
    (show Continuous (fun x => 3 * a / 2 * u x ^ 2) by fun_prop).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have idiff : Integrable (fun x => w x ^ 3 - 3 * a / 2 * u x ^ 2) P := iw.sub iu
  have hzero : ∫ x, D x ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg hnn)
    unfold D
    rw [integral_add idiff (integrable_const _), integral_sub iw iu, integral_const_mul,
      harea, integral_const, probReal_univ, one_smul]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    (hD.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hzero
  have hpt : D = fun _ => 0 := Measure.eq_of_ae_eq hae hD continuous_const
  intro x
  have hDx : D x = 0 := congrFun hpt x
  rw [hid] at hDx
  have heq : (u x - a) ^ 2 * (u x + a / 2) = 0 := by linarith [h1 x, h2 x]
  have hsq := (mul_eq_zero.mp heq).resolve_right (hp x).ne'
  have hua : u x = a := by nlinarith
  have hw3 : w x ^ 3 = u x ^ 3 := by linarith
  exact ⟨hua, ((pow_left_strictMonoOn₀ (M₀ := ℝ) (n := 3) (by decide)).injOn
    ((h0 x).trans (huw x)) (h0 x) hw3).trans hua⟩

end Cube

/-- A cut at endpoint `S` has unscaled delay `v(S) - S v'(S)`. -/
def affineDelay (v v' : Ω → ℝ → ℝ) (x : Ω) (s : ℝ) := v x s - s * v' x s

lemma affineDelay_hasDerivAt {v v' : Ω → ℝ → ℝ} {x : Ω} {s y : ℝ}
    (hv : HasDerivAt (v x) (v' x s) s) (hv' : HasDerivAt (v' x) y s) :
    HasDerivAt (affineDelay v v' x) (-s * y) s := by
  refine (hv.sub ((hasDerivAt_id' s).mul hv')).congr_deriv ?_
  ring

theorem affineDelay_mono {v v' v'' : Ω → ℝ → ℝ}
    (hv : ∀ x s, 0 ≤ s → HasDerivAt (v x) (v' x s) s)
    (hv' : ∀ x s, 0 ≤ s → HasDerivAt (v' x) (v'' x s) s)
    (hneg : ∀ x s, 0 ≤ s → v'' x s ≤ 0) (x : Ω) :
    MonotoneOn (affineDelay v v' x) (Ici 0) := by
  have hd (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :=
    affineDelay_hasDerivAt (hv x s hs) (hv' x s hs)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => -s * v'' x s)
    (convex_Ici 0) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) ?_
  intro s hs
  have hs0 : 0 ≤ s := interior_subset hs
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs0) (hneg x s hs0)

/-- Change of sky measure in the cubic term. `κ² = dΩ / dΩ_z` and `u_z = κ V`. -/
lemma cubic_change_of_sky {κ : ℝ} (hκ : 0 < κ) (V : ℝ) :
    (κ * V) ^ 3 / κ ^ 2 = κ * V ^ 3 := by
  field_simp

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι : Type*} {l : Filter ι} [l.NeBot]

/-- In a limiting rest sky, the finite bound `2E ≥ a + ν⟨u³⟩_z` at equality
bounds the cubic mean of the unscaled delay on **each fixed level**. -/
theorem fixed_cubic_bound {a ν : ℝ} (hν : 0 < ν)
    {V : Ω → ℝ → ℝ} (hmono : ∀ x, MonotoneOn (V x) (Ici 0))
    (hnn : ∀ x t, 0 ≤ t → 0 ≤ V x t)
    (hc : ∀ t, 0 ≤ t → Continuous (fun x => V x t))
    {S κ : ι → Ω → ℝ} {b E : ι → ℝ}
    (hS : ∀ T, ∀ᶠ k in l, ∀ x, T ≤ S k x)
    (hb : Tendsto b l (𝓝 1)) (hκ : ∀ᶠ k in l, ∀ x, b k ≤ κ k x)
    (hi : ∀ᶠ k in l, Integrable (fun x => (κ k x * V x (S k x)) ^ 3 / κ k x ^ 2) P)
    (hfin : ∀ᶠ k in l, a + ν * (∫ x, (κ k x * V x (S k x)) ^ 3 / κ k x ^ 2 ∂P) ≤ 2 * E k)
    (heq : Tendsto E l (𝓝 (mν ν a))) :
    ∀ T, 0 ≤ T → (∫ x, V x T ^ 3 ∂P) ≤ a ^ 3 := by
  intro T hT
  have il : Integrable (fun x => V x T ^ 3) P :=
    ((hc T hT).pow 3).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcomp : ∀ᶠ k in l, a + ν * (b k * (∫ x, V x T ^ 3 ∂P)) ≤ 2 * E k := by
    filter_upwards [hS T, hκ, hi, hfin, hb.eventually (lt_mem_nhds zero_lt_one)]
      with k hSk hκk hik hfk hbk
    refine le_trans ?_ hfk
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hν.le
    rw [← integral_const_mul]
    refine integral_mono (il.const_mul _) hik (fun x => ?_)
    change b k * V x T ^ 3 ≤ (κ k x * V x (S k x)) ^ 3 / κ k x ^ 2
    have hκp := lt_of_lt_of_le hbk (hκk x)
    rw [cubic_change_of_sky hκp]
    exact mul_le_mul (hκk x)
      (pow_le_pow_left₀ (hnn x T hT) (hmono x hT (hT.trans (hSk x)) (hSk x)) 3)
      (pow_nonneg (hnn x T hT) _) hκp.le
  have hm := le_of_tendsto_of_tendsto
    (((hb.mul_const _).const_mul ν).const_add a) (heq.const_mul 2) hcomp
  unfold mν at hm
  apply le_of_mul_le_mul_left _ hν
  linarith

/-- **AdS equality from the averaged finite-cut inequality.** The endpoints
go uniformly to infinity, and the change-of-sky factors have a common lower
bound tending to one. The mean cubic improvement in the cosmological term
forces each delay to be constant, hence every concave radial profile is affine.
In particular the initial radius is constant in the limiting rest sky. -/
theorem ads_affine_of_averaged_equality [P.IsOpenPosMeasure]
    {v v' v'' : Ω → ℝ → ℝ} {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    (hv : ∀ x s, 0 ≤ s → HasDerivAt (v x) (v' x s) s)
    (hv' : ∀ x s, 0 ≤ s → HasDerivAt (v' x) (v'' x s) s)
    (hneg : ∀ x s, 0 ≤ s → v'' x s ≤ 0)
    (hc : ∀ x, ContinuousOn (v'' x) (Ici 0))
    (hvc : ∀ s, 0 ≤ s → Continuous (fun x => v x s))
    (hvc' : ∀ s, 0 ≤ s → Continuous (fun x => v' x s))
    (h0 : ∀ x, 0 ≤ v x 0) (harea : ∫ x, v x 0 ^ 2 ∂P = a ^ 2)
    {S κ : ι → Ω → ℝ} {b E : ι → ℝ}
    (hS : ∀ T, ∀ᶠ k in l, ∀ x, T ≤ S k x)
    (hb : Tendsto b l (𝓝 1)) (hκ : ∀ᶠ k in l, ∀ x, b k ≤ κ k x)
    (hi : ∀ᶠ k in l,
      Integrable (fun x => (κ k x * affineDelay v v' x (S k x)) ^ 3 / κ k x ^ 2) P)
    (hfin : ∀ᶠ k in l, a + ν *
      (∫ x, (κ k x * affineDelay v v' x (S k x)) ^ 3 / κ k x ^ 2 ∂P) ≤ 2 * E k)
    (heq : Tendsto E l (𝓝 (mν ν a))) :
    ∀ x s, 0 ≤ s → v x 0 = a ∧ v'' x s = 0 ∧ v x s = a + s * v' x 0 := by
  have hmono := affineDelay_mono hv hv' hneg
  have hle (x : Ω) (s : ℝ) (hs : 0 ≤ s) : v x 0 ≤ affineDelay v v' x s := by
    simpa [affineDelay] using hmono x (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs hs
  have hdc (s : ℝ) (hs : 0 ≤ s) : Continuous (fun x => affineDelay v v' x s) :=
    (hvc s hs).sub (continuous_const.mul (hvc' s hs))
  have hcube := fixed_cubic_bound hν hmono (fun x s hs => (h0 x).trans (hle x s hs))
    hdc hS hb hκ hi hfin heq
  have he (s : ℝ) (hs : 0 ≤ s) := cubic_profile_rigidity ha (hvc 0 le_rfl) (hdc s hs) h0
    (fun x => hle x s hs) harea (hcube s hs)
  intro x s hs
  have hzpos (t : ℝ) (ht : 0 < t) : v'' x t = 0 := by
    have hh : affineDelay v v' x =ᶠ[𝓝 t] fun _ => a := by
      filter_upwards [le_mem_nhds ht] with u hu
      exact (he u hu x).2
    have hd := affineDelay_hasDerivAt (hv x t ht.le) (hv' x t ht.le)
    have hmul := hd.unique ((hasDerivAt_const t a).congr_of_eventuallyEq hh)
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr ht.ne')
  have hz (t : ℝ) (ht : 0 ≤ t) : v'' x t = 0 := by
    rcases ht.eq_or_lt with h | h
    · subst t
      have hl : Tendsto (v'' x) (𝓝[>] 0) (𝓝 (v'' x 0)) :=
        (((hc x) 0 le_rfl).mono Ioi_subset_Ici_self).tendsto
      exact tendsto_nhds_unique hl (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun y hy => (hzpos y hy).symm))
    exact hzpos t h
  refine ⟨(he s hs x).1, hz s hs, ?_⟩
  rw [← (he s hs x).1]
  exact affine_of_vpp_zero (S := s) (fun t ht => hv x t ht.1)
    (fun t ht => by rw [← hz t ht.1]; exact hv' x t ht.1) s ⟨hs, le_rfl⟩

/-- In the affine case the focusing equation forces both nonnegative
sources to vanish. -/
theorem focusing_sources_vanish {r σ j : ℝ} (hr : 0 < r) (hj : 0 ≤ j)
    (hf : (σ ^ 2 + j) * r = 0) : σ = 0 ∧ j = 0 := by
  have := (mul_eq_zero.mp hf).resolve_right hr.ne'
  constructor <;> nlinarith [sq_nonneg σ]

/-! ## The current, the matter term, and the transverse expansion -/

section Remainder

variable {A : Type*} [NormedAddCommGroup A]

/-- On a fixed interval compare the current with its finite-frame translate.
The loss is quadratic in the change of connection, independently of the size of the current. -/
lemma shifted_current_integral {w : ℝ → A} {e : ℝ → ℝ} {a T S δ : ℝ}
    (hw : Continuous w) (he : Continuous e) (hne : ∀ s, 0 ≤ s → 0 ≤ e s)
    (hT : 0 ≤ T) (hS : T ≤ S) {η : A} (hη : ‖η‖ ≤ δ) :
    1 / 2 * (∫ s in (0:ℝ)..T, ‖w s‖ ^ 2 + (a + s) ^ 2 * e s) - T * δ ^ 2 ≤
      ∫ s in (0:ℝ)..S, ‖w s + η‖ ^ 2 + (a + s) ^ 2 * e s := by
  let f (s : ℝ) := ‖w s‖ ^ 2 + (a + s) ^ 2 * e s
  let g (s : ℝ) := ‖w s + η‖ ^ 2 + (a + s) ^ 2 * e s
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have hb : (∫ s in (0:ℝ)..T, 1 / 2 * f s - δ ^ 2) ≤ ∫ s in (0:ℝ)..T, g s := by
    refine intervalIntegral.integral_mono_on hT
      (((cf.intervalIntegrable _ _).const_mul _).sub intervalIntegrable_const)
      (cg.intervalIntegrable _ _) (fun s hs => ?_)
    have hle : ‖w s‖ ≤ ‖w s + η‖ + δ := by
      simpa using (norm_sub_le (w s + η) η).trans (add_le_add le_rfl hη)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    unfold f g
    nlinarith [sq_nonneg (‖w s + η‖ - δ), mul_nonneg (sq_nonneg (a + s)) (hne s hs.1)]
  rw [intervalIntegral.integral_sub ((cf.intervalIntegrable _ _).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  refine hb.trans (intervalIntegral.integral_mono_interval le_rfl hT hS ?_
    (cg.intervalIntegrable _ _))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hne s hs.1.le))

/-- Density after changing to the fixed rest sky and scaling the reference
affine parameter to unit final slope. Here `η` is the additive change of
the normal connection, and `κ² = dΩ / dΩ_z`. Dropping the appended tail
only lowers this quantity. -/
def affineCost (a ν p κ S : ℝ) (w : ℝ → A) (η : A) (e : ℝ → ℝ) : ℝ :=
  a / κ + ν * κ * a ^ 3 + κ * (a ^ 2 * p +
    ∫ s in (0:ℝ)..S, ‖w s + η‖ ^ 2 + (a + s) ^ 2 * e s)

lemma affineCost_lower {a ν p κ S T b d δ : ℝ} {w : ℝ → A} {η : A} {e : ℝ → ℝ}
    (ha : 0 < a) (hν : 0 ≤ ν) (hp : 0 ≤ p) (hT : 0 ≤ T) (hS : T ≤ S)
    (hb : 1 / 2 ≤ b) (hκ : b ≤ κ) (hd : κ ≤ d)
    (hw : Continuous w) (he : Continuous e) (hne : ∀ s, 0 ≤ s → 0 ≤ e s)
    (hη : ‖η‖ ≤ δ) :
    a * (2 - d) + ν * b * a ^ 3 - T * δ ^ 2 / 2 +
        1 / 4 * (a ^ 2 * p + ∫ s in (0:ℝ)..T, ‖w s‖ ^ 2 + (a + s) ^ 2 * e s) ≤
      affineCost a ν p κ S w η e := by
  have hκ0 : 0 < κ := by linarith
  have hrec : a * (2 - d) ≤ a / κ := by
    rw [le_div_iff₀ hκ0, mul_assoc]
    nth_rw 2 [← mul_one a]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (κ - 1)]) ha.le
  have hc := shifted_current_integral (a := a) hw he hne hT hS hη
  have hq : 0 ≤ a ^ 2 * p := mul_nonneg (sq_nonneg _) hp
  have hn : 0 ≤ a ^ 2 * p + ∫ s in (0:ℝ)..S, ‖w s + η‖ ^ 2 + (a + s) ^ 2 * e s :=
    add_nonneg hq (intervalIntegral.integral_nonneg (hT.trans hS) fun s hs =>
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hne s hs.1)))
  have hmul := mul_le_mul_of_nonneg_right (hb.trans hκ) hn
  have hcub := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ hν)
    (pow_nonneg ha.le 3)
  unfold affineCost
  linarith

/-- At equality the finite-cut lower bound from `eq:flat` and `eq:balance`
forces the initial transverse expansion, current and matter to vanish.
The endpoints may depend on direction. The change in normal connection
need only go uniformly to zero. -/
theorem ads_zero_of_affine_cost [P.IsOpenPosMeasure] {a ν : ℝ}
    (ha : 0 < a) (hν : 0 ≤ ν)
    {p : Ω → ℝ} {w : Ω → ℝ → A} {e : Ω → ℝ → ℝ}
    (hp : Continuous p) (hp0 : ∀ x, 0 ≤ p x)
    (hw : Continuous (Function.uncurry w)) (he : Continuous (Function.uncurry e))
    (hne : ∀ x s, 0 ≤ s → 0 ≤ e x s)
    {S κ : ι → Ω → ℝ} {η : ι → Ω → A} {b d δ E : ι → ℝ}
    (hS : ∀ T, ∀ᶠ k in l, ∀ x, T ≤ S k x)
    (hb : Tendsto b l (𝓝 1)) (hd : Tendsto d l (𝓝 1)) (hδ : Tendsto δ l (𝓝 0))
    (hκ : ∀ᶠ k in l, ∀ x, b k ≤ κ k x ∧ κ k x ≤ d k ∧ ‖η k x‖ ≤ δ k)
    (hi : ∀ᶠ k in l,
      Integrable (fun x => affineCost a ν (p x) (κ k x) (S k x) (w x) (η k x) (e x)) P)
    (hfin : ∀ᶠ k in l, (∫ x,
      affineCost a ν (p x) (κ k x) (S k x) (w x) (η k x) (e x) ∂P) ≤ 2 * E k)
    (heq : Tendsto E l (𝓝 (mν ν a))) :
    ∀ x, p x = 0 ∧ ∀ t, 0 ≤ t → w x t = 0 ∧ e x t = 0 := by
  let f : Ω → ℝ → ℝ := fun x s => ‖w x s‖ ^ 2 + (a + s) ^ 2 * e x s
  have cf : Continuous (Function.uncurry f) :=
    (hw.norm.pow 2).add (((continuous_const.add continuous_snd).pow 2).mul he)
  have fnn (x : Ω) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ f x s :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hne x s hs))
  let Q : ℝ → Ω → ℝ := fun T x => a ^ 2 * p x + ∫ s in (0:ℝ)..T, f x s
  have hz (T : ℝ) (hT : 0 ≤ T) (x : Ω) : Q T x = 0 := by
    have cQ : Continuous (Q T) := (continuous_const.mul hp).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cf _ _)
    have iQ : Integrable (Q T) P :=
      cQ.integrable_of_hasCompactSupport (.of_compactSpace _)
    have nQ (y : Ω) : 0 ≤ Q T y := add_nonneg (mul_nonneg (sq_nonneg _) (hp0 y))
      (intervalIntegral.integral_nonneg hT fun s hs => fnn y s hs.1)
    let B (k : ι) := a * (2 - d k) + ν * b k * a ^ 3 - T * δ k ^ 2 / 2
    have hcomp : ∀ᶠ k in l, B k + 1 / 4 * (∫ y, Q T y ∂P) ≤ 2 * E k := by
      filter_upwards [hS T, hκ, hi, hfin, hb.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
        with k hsk hkk hik hfk hbk
      have im : Integrable (fun y => 1 / 4 * Q T y) P := iQ.const_mul _
      have hlt := integral_mono (f := fun y => B k + 1 / 4 * Q T y)
        ((integrable_const (B k)).add im) hik
        (fun y => affineCost_lower ha hν (hp0 y) hT (hsk y) hbk (hkk y).1 (hkk y).2.1
          (hw.uncurry_left y) (he.uncurry_left y) (hne y) (hkk y).2.2)
      rw [integral_add (integrable_const _) im, integral_const, probReal_univ, one_smul,
        integral_const_mul] at hlt
      exact hlt.trans hfk
    have hbnd : Tendsto B l (𝓝 (a + ν * a ^ 3)) := by
      have h := (((hd.const_sub 2).const_mul a).add ((hb.const_mul ν).mul_const (a ^ 3))).sub
        (((hδ.pow 2).const_mul T).div_const 2)
      norm_num at h
      exact h
    have hiq := le_of_tendsto_of_tendsto (hbnd.add_const _) (heq.const_mul 2) hcomp
    unfold mν at hiq
    have hzq : ∫ y, Q T y ∂P = 0 := le_antisymm (by linarith) (integral_nonneg nQ)
    have hae := (integral_eq_zero_iff_of_nonneg nQ iQ).mp hzq
    exact congrFun (Measure.eq_of_ae_eq hae cQ continuous_const) x
  intro x
  have h0 : a ^ 2 * p x = 0 := by simpa [Q] using hz 0 le_rfl x
  refine ⟨(mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ ha.ne'), fun t ht => ?_⟩
  have hf0 : f x t = 0 := by
    by_contra h
    have ip := intervalIntegral.integral_pos (by linarith : (0:ℝ) < t + 1)
      (cf.uncurry_left x).continuousOn (fun s hs => fnn x s hs.1.le)
      ⟨t, ⟨ht, by linarith⟩, lt_of_le_of_ne (fnn x t ht) (Ne.symm h)⟩
    have hq := hz (t + 1) (by linarith) x
    unfold Q at hq
    linarith
  unfold f at hf0
  have hne0 := mul_nonneg (sq_nonneg (a + t)) (hne x t ht)
  have hnw : ‖w x t‖ = 0 := by nlinarith
  have haa : (a + t) ^ 2 ≠ 0 := by positivity
  rw [hnw, zero_pow two_ne_zero, zero_add] at hf0
  exact ⟨norm_eq_zero.mp hnw, (mul_eq_zero.mp hf0).resolve_left haa⟩

end Remainder

/-- Integration of `eq:cross` on the resulting round vacuum levels.
The zero initial transverse expansion fixes the mass parameter. -/
theorem ads_cross_trace {a ν : ℝ} (ha : 0 < a) {p : ℝ → ℝ} (hp : p 0 = 0)
    (hcross : ∀ s, 0 ≤ s → HasDerivAt (fun t => (a + t) ^ 2 * p t)
      (-1 - 3 * ν * (a + s) ^ 2) s) {s : ℝ} (hs : 0 ≤ s) :
    p s = -(1 - 2 * mν ν a / (a + s) + ν * (a + s) ^ 2) / (a + s) := by
  let F (t : ℝ) := (a + t) ^ 2 * p t + t + ν * (a + t) ^ 3
  have hF : ∀ t ∈ uIcc (0:ℝ) s, HasDerivAt F 0 t := by
    rw [uIcc_of_le hs]
    intro t ht
    refine (((hcross t ht.1).add (hasDerivAt_id' t)).add
      ((((hasDerivAt_id' t).const_add a).pow 3).const_mul ν)).congr_deriv ?_
    push_cast; ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hF intervalIntegrable_const
  simp only [F, hp, intervalIntegral.integral_zero, mul_zero, add_zero, zero_add] at he
  have hR : 0 < a + s := by positivity
  unfold mν
  field_simp
  linarith

/-! ## Full support and a spherical equality witness -/

open NullPenrose.Fit NullPenrose.SphereGreenOperator

/-- The physical round probability measure in these theorems has full support,
including both poles of the angular chart. -/
theorem round_sky_full_support : skyMeasure.IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨x, hx⟩ hμ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x hx
  let f (y : Sph) := max (r - dist y x) 0
  have hf : Continuous f := by unfold f; fun_prop
  have hz : (fun y => f y ^ 2) =ᵐ[skyMeasure] fun _ => 0 := by
    filter_upwards [show ∀ᵐ y ∂skyMeasure, y ∉ U from by simpa [ae_iff] using hμ] with y hy
    have hle : r ≤ dist y x := not_lt.mp (fun h => hy (hball h))
    simp [f, max_eq_right (sub_nonpos.mpr hle)]
  have h0 := NullPenrose.Potential.eq_zero_of_integral_sq hf
    ((integral_congr_ae hz).trans (integral_zero _ _)) x
  simp [f, hr.le] at h0
  linarith

/-- The hypotheses of the averaged rigidity argument hold on the actual
round sky for arbitrary positive affine slopes and arbitrary nonnegative
terminal graph offsets. All cuts have energy `mν ν a`. -/
theorem ads_round_witness {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {c g : Sph → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 < c x) (hg : ∀ x, 0 ≤ g x) :
    ∃ v v' : Sph → ℝ → ℝ,
      (∀ x s, HasDerivAt (v x) (v' x s) s ∧ 0 < v' x s) ∧
      (∀ k : ℝ, (∫ x, affineDelay v v' x (k + g x) ^ 3 ∂skyMeasure) = a ^ 3) ∧
      (∀ x s, 0 ≤ s → v x 0 = a ∧ v x s = a + s * c x) := by
  let _ := round_sky_full_support
  let v (x : Sph) (s : ℝ) := a + s * c x
  let v' (x : Sph) (_ : ℝ) := c x
  have hd (x : Sph) (s : ℝ) : HasDerivAt (v x) (v' x s) s := by
    simpa [v, v'] using ((hasDerivAt_id' s).mul_const (c x)).const_add a
  have hV (x : Sph) (s : ℝ) : affineDelay v v' x s = a := by simp [affineDelay, v, v']
  have hS (T : ℝ) : ∀ᶠ k in atTop, ∀ x, T ≤ k + g x := by
    filter_upwards [eventually_ge_atTop T] with k hk x
    linarith [hg x]
  have hh := ads_affine_of_averaged_equality (P := skyMeasure) (v := v) (v' := v')
    (v'' := fun _ _ => 0) (S := fun k x => k + g x) (κ := fun _ _ => 1)
    (b := fun _ => 1) (E := fun _ => mν ν a) ha hν (fun x s _ => hd x s)
    (fun x s _ => hasDerivAt_const s (c x)) (fun _ _ _ => le_rfl)
    (fun _ => continuousOn_const) (fun _ _ => continuous_const.add (continuous_const.mul hc))
    (fun _ _ => hc) (fun x => by simp [v, ha.le]) (by simp [v]) hS tendsto_const_nhds
    (.of_forall fun _ _ => le_rfl)
    (.of_forall fun _ => by simp only [hV]; exact integrable_const _)
    (.of_forall fun _ => by simp [hV, mν]; linarith) tendsto_const_nhds
  exact ⟨v, v', fun x s => ⟨hd x s, hc0 x⟩, fun k => by simp [hV],
    fun x s hs => ⟨(hh x s hs).1, (hh x s hs).2.2⟩⟩

end

end NullPenrose.Uniformization
