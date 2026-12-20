module

public import NullPenrose.Uniformization.CZCover
public import NullPenrose.Potential.SphereSchauderKernel

/-!
# Chord caps and quadratic averages on the round sky

The normalized area of a cap of chord radius `r ≤ 2` is `r² / 4`.
All radii are allowed in the doubling and local average estimates,
including those for which the cap is the entire sphere.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Calderon

noncomputable section

open MeasureTheory Set Metric Filter
open NullPenrose.Fit NullPenrose.SphereGreenOperator NullPenrose.Potential.Schauder
open scoped ENNReal

lemma chord (x y : Sph) : dist x y = ‖(x:Fit.E3) - y‖ := by rw [Subtype.dist_eq, dist_eq_norm]

lemma diameter (x y : Sph) : dist x y ≤ 2 := by
  rw [chord]
  exact norm_sub_le_two x y

lemma ball_full (x : Sph) {r : ℝ} (hr : 2 < r) : ball x r = univ :=
  Set.eq_univ_of_forall fun y => mem_ball.mpr ((diameter y x).trans_lt hr)

/-- Exact normalized area of the open chord cap. -/
theorem cap_area (x : Sph) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2) :
    skyMeasure.real (ball x r) = r ^ 2 / 4 := by
  let g : ℝ → ℝ≥0∞ := (Iio r).indicator 1
  have h := lintegral_dist x g (measurable_const.indicator measurableSet_Iio)
  have he : (fun y : Sph => g ‖(y : Fit.E3) - x‖) = (ball x r).indicator 1 := by
    funext y
    simp [g, Set.indicator, mem_ball, chord]
  have hm : (fun ρ => ENNReal.ofReal (ρ/2) * g ρ) =
      (Iio r).indicator (fun ρ => ENNReal.ofReal (ρ/2)) := by
    funext ρ
    by_cases hρ : ρ ∈ Iio r <;> simp [g, hρ]
  have hs : Iio r ∩ Icc 0 2 = Ico 0 r := by
    ext ρ
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.le.trans hr'⟩
  rw [he, lintegral_indicator_one measurableSet_ball, hm,
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hs] at h
  have hi : IntegrableOn (fun ρ : ℝ => ρ/2) (Ico 0 r) :=
    ((continuous_id.div_const (2:ℝ)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ico 0 r)] (fun ρ => ρ/2) :=
    (ae_restrict_iff' measurableSet_Ico).mpr (.of_forall fun _ hρ => div_nonneg hρ.1 (by norm_num))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← integral_Icc_eq_integral_Ico,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_div, integral_id, show (r ^ 2 - 0 ^ 2) / 2 / 2 = r ^ 2 / 4 by ring] at h
  rw [Measure.real, h, ENNReal.toReal_ofReal (by positivity)]

lemma cap_area_le (x : Sph) {r : ℝ} (hr : 0 ≤ r) : skyMeasure.real (ball x r) ≤ r ^ 2 / 4 := by
  rcases le_or_gt r 2 with h | h
  · exact (cap_area x hr h).le
  · exact measureReal_le_one.trans (by nlinarith)

lemma cap_area_pos (x : Sph) {r : ℝ} (hr : 0 < r) : 0 < skyMeasure.real (ball x r) := by
  rcases le_or_gt r 2 with h | h
  · rw [cap_area x hr.le h]
    positivity
  · rw [ball_full x h, probReal_univ]; norm_num

theorem cap_doubling (x : Sph) {r a : ℝ} (hr : 0 < r) (ha : 1 ≤ a) :
    skyMeasure.real (ball x (a*r)) ≤ a ^ 2 * skyMeasure.real (ball x r) := by
  rcases le_or_gt r 2 with h | h
  · rw [cap_area x hr.le h]
    exact (cap_area_le x (mul_nonneg (by linarith) hr.le)).trans_eq (by ring)
  · rw [ball_full x h, probReal_univ]
    exact measureReal_le_one.trans (by nlinarith)

variable {f g : Sph → ℝ} {x : Sph} {b r : ℝ}

lemma int_cont (hf : Continuous f) : Integrable f skyMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Control of every centered quadratic mean at one point. -/
def Good (x : Sph) (f : Sph → ℝ) (b : ℝ) : Prop :=
  ∀ r > 0, (∫ y in ball x r, f y ^ 2 ∂skyMeasure) ≤ b ^ 2 * skyMeasure.real (ball x r)

lemma Good.global (h : Good x f b) : (∫ y, f y ^ 2 ∂skyMeasure) ≤ b ^ 2 := by
  simpa only [ball_full x (by norm_num : (2:ℝ) < 3), setIntegral_univ, probReal_univ, mul_one]
    using h 3 (by norm_num)

lemma Good.mean (h : Good x f b) (hf : Continuous f) (hb : 0 < b) (hr : 0 < r) :
    (∫ y in ball x r, f y ∂skyMeasure) ≤ b * skyMeasure.real (ball x r) := by
  have h₁ : Integrable (fun y => 2*b*f y) skyMeasure := (int_cont hf).const_mul _
  have h₂ : Integrable (fun y => f y ^ 2 + b ^ 2) skyMeasure :=
    int_cont ((hf.pow 2).add continuous_const)
  have hi := setIntegral_mono_on h₁.integrableOn h₂.integrableOn
    (measurableSet_ball (x := x) (ε := r)) (fun y _ => by nlinarith [sq_nonneg (f y - b)])
  rw [integral_const_mul, integral_add (int_cont (f := fun y => f y ^ 2) (hf.pow 2)).integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul] at hi
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
  linarith [h r hr]

/-- A large quadratic mean forces mass above half the level. -/
lemma tail_lower (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y) (hb : 0 < b)
    (h : b ^ 2 * skyMeasure.real (ball x r) < ∫ y in ball x r, f y ^ 2 ∂skyMeasure) :
    b ^ 2 * skyMeasure.real (ball x r) ≤
      2 * ∫ y in ball x r, tail (b/2) (f y) ∂skyMeasure := by
  have hs (y : Sph) : f y ^ 2 ≤ (b/2) ^ 2 + tail (b/2) (f y) := by
    unfold tail
    split <;> nlinarith [hf₀ y]
  have hi := setIntegral_mono_on (int_cont (f := fun y => f y ^ 2) (hf.pow 2)).integrableOn
    ((integrable_const _).add (int_tail (μ := skyMeasure) hf (b/2))).integrableOn
    (measurableSet_ball (x := x) (ε := r)) (fun y _ => hs y)
  simp only [Pi.add_apply] at hi
  rw [integral_add (integrable_const _) (int_tail hf _).integrableOn,
    setIntegral_const, smul_eq_mul] at hi
  linarith [show 0 ≤ b ^ 2 * skyMeasure.real (ball x r) by positivity]

/-- A large point has a cap whose quadratic average is large but
whose double has average below the threshold. -/
theorem last_bad (hg : Continuous g) (hb : 0 < b) (hx : b < g x)
    (hL : (∫ y, g y ^ 2 ∂skyMeasure) ≤ b ^ 2) :
    ∃ r > 0, b ^ 2 * skyMeasure.real (ball x r) < (∫ y in ball x r, g y ^ 2 ∂skyMeasure) ∧
      (∫ y in ball x (2*r), g y ^ 2 ∂skyMeasure) ≤ b ^ 2 * skyMeasure.real (ball x (2*r)) := by
  let R := {r : ℝ | 0 < r ∧ b ^ 2 * skyMeasure.real (ball x r) <
    ∫ y in ball x r, g y ^ 2 ∂skyMeasure}
  have hbdd : BddAbove R := by
    refine ⟨2, fun r hr => le_of_not_gt fun hr' => ?_⟩
    have h := hr.2
    rw [ball_full x hr', setIntegral_univ, probReal_univ, mul_one] at h
    exact hL.not_gt h
  obtain ⟨c, hc, hc'⟩ := exists_between hx
  obtain ⟨s, hs, h⟩ := Metric.eventually_nhds_iff.mp
    (hg.continuousAt (x := x) |>.eventually (lt_mem_nhds hc'))
  have hs' : s ∈ R := by
    refine ⟨hs, ?_⟩
    have hi := setIntegral_mono_on (integrable_const (μ := skyMeasure) (c ^ 2)).integrableOn
      (int_cont (f := fun y => g y ^ 2) (hg.pow 2)).integrableOn (measurableSet_ball (x := x) (ε := s))
      (fun y hy => pow_le_pow_left₀ (hb.trans hc).le (h (mem_ball.mp hy)).le 2)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hi
    exact (mul_lt_mul_of_pos_right (by nlinarith) (cap_area_pos x hs)).trans_le hi
  have hsup : 0 < sSup R := hs.trans_le (le_csSup hbdd hs')
  obtain ⟨r, hr, hr'⟩ := exists_lt_of_lt_csSup (show R.Nonempty from ⟨s, hs'⟩)
    (half_lt_self hsup)
  refine ⟨r, hr.1, hr.2, le_of_not_gt fun hbad => ?_⟩
  have hle := le_csSup hbdd (show 2*r ∈ R from ⟨by linarith [hr.1], hbad⟩)
  linarith

/-- The annulus at radius `R` contributes at most `L b/R`. Summing
outward is finite because all chords have length at most two. -/
theorem Good.off_cap (h : Good x f b) (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y)
    (hb : 0 < b) {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    {k : Sph → ℝ} (hi : Integrable k skyMeasure) (hn : ∀ y, 0 ≤ k y)
    (hz : ∀ y, dist y x < R → k y = 0)
    (hk : ∀ y, R ≤ dist y x → k y * dist y x ^ 3 ≤ L * f y) :
    (∫ y, k y ∂skyMeasure) ≤ 2 * L * b / R := by
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (2/R) (by norm_num : (1:ℝ) < 2)
  have hs := (div_lt_iff₀ hR).mp hn'
  clear hn'
  induction n generalizing R k with
  | zero =>
    rw [pow_zero, one_mul] at hs
    have he : k = 0 := funext fun y => hz y ((diameter y x).trans_lt hs)
    simp only [he, Pi.zero_apply, integral_zero]
    positivity
  | succ n ih =>
    have h₂ : 0 < 2*R := by positivity
    let B := ball x (2*R)
    have hB : MeasurableSet B := measurableSet_ball
    have h₁ : (∫ y in B, k y ∂skyMeasure) ≤ L * b / R := by
      have hm : (∫ y in B, k y ∂skyMeasure) ≤
          ∫ y in B, (L / R ^ 3) * f y ∂skyMeasure := by
        refine setIntegral_mono_on hi.integrableOn ((int_cont hf).const_mul _).integrableOn hB ?_
        intro y _
        rcases lt_or_ge (dist y x) R with hy | hy
        · rw [hz y hy]
          exact mul_nonneg (by positivity) (hf₀ y)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < R ^ 3)]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hy 3) (hn y)).trans (hk y hy)
      rw [integral_const_mul] at hm
      have harea : skyMeasure.real B ≤ R ^ 2 := (cap_area_le x h₂.le).trans_eq (by ring)
      refine hm.trans ((mul_le_mul_of_nonneg_left
        ((h.mean hf hb h₂).trans (mul_le_mul_of_nonneg_left harea hb.le))
        (show 0 ≤ L / R ^ 3 by positivity)).trans_eq ?_)
      field_simp
    have hgt : 2 < (2:ℝ) ^ n * (2 * R) := by rw [pow_succ, mul_assoc] at hs; exact hs
    have htail := ih h₂ (hi.indicator hB.compl)
      (fun y => Set.indicator_nonneg (fun z _ => hn z) y)
      (fun y hy => Set.indicator_of_notMem (notMem_compl_iff.mpr (show y ∈ B from mem_ball.mpr hy)) _)
      (fun y hy => by
        rw [Set.indicator_of_mem (show y ∈ Bᶜ from not_lt.mpr hy)]
        exact hk y (by linarith)) hgt
    rw [integral_indicator hB.compl, setIntegral_compl hB hi] at htail
    have hhalf : 2 * L * b / (2 * R) = L * b / R := by field_simp
    rw [hhalf] at htail
    rw [show 2 * L * b / R = L * b / R + L * b / R by ring]
    linarith only [h₁, htail]

end

end NullPenrose.Uniformization.Calderon
