module

public import NullPenrose.Uniformization.SobolevConvolution
public import NullPenrose.Uniformization.SobolevNorm

/-!
# Strong convergence of the spherical averages

The polynomial averages are contractions in Lᵖ. They identify
the completion of the smooth graph with the weak Sobolev space
defined directly by rotation tests.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon
open scoped ContDiff


namespace Mollifier

variable (p : Index) (n : ℕ)

/-- Jensen's inequality for the mass-one polynomial kernel. -/
lemma weighted (f : SF) (x : Sph) :
    |(average p n (includeC p f)).sf x| ^ p.val ≤
      ∫ y, |f y| ^ p.val * kernel n (pt x) (pt y) ∂skyMeasure := by
  let K := poly n (pt x)
  have hp := pos p
  have hq := q_pos p
  have hk (y : Sph) : 0 ≤ K y := nonneg n x y
  let u : SF := ⟨fun y => |f y| * K y ^ (1/p.val),
    f.continuous.abs.mul (K.continuous.rpow_const (fun _ => .inr (by positivity)))⟩
  let v : SF := ⟨fun y => K y ^ (1/q p),
    K.continuous.rpow_const (fun _ => .inr (by positivity))⟩
  have hu (y) : 0 ≤ u y := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hk _) _)
  have hv (y) : 0 ≤ v y := Real.rpow_nonneg (hk _) _
  have hpu (y) : u y ^ p.val = |f y| ^ p.val * K y := by
    change (|f y| * K y ^ (1/p.val)) ^ p.val = _
    rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (hk _) _), ← Real.rpow_mul (hk _),
      one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hpv (y) : v y ^ q p = K y := by
    change (K y ^ (1/q p)) ^ q p = _
    rw [← Real.rpow_mul (hk _), one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  have he (y) : u y * v y = |f y| * K y := by
    change |f y| * K y ^ (1/p.val) * K y ^ (1/q p) = _
    rw [mul_assoc, ← Real.rpow_add' (hk _) (by positivity), one_div, one_div,
      (Real.holderConjugate_iff.mp (conjugate p)).2, Real.rpow_one]
  have : Fact (1 ≤ ENNReal.ofReal p.val) := ⟨ENNReal.one_le_ofReal.mpr (gt_one p).le⟩
  have : Fact (1 ≤ ENNReal.ofReal (q p)) := ⟨ENNReal.one_le_ofReal.mpr (q_gt_one p).le⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (conjugate p)
    (.of_forall hu) (.of_forall hv)
    (ContinuousMap.memLp skyMeasure ℝ u) (ContinuousMap.memLp skyMeasure ℝ v)
  have hmass : (∫ y, K y ∂skyMeasure) = 1 := mass n x
  simp only [he, hpu, hpv, hmass, Real.one_rpow, mul_one] at h
  have ht : |(average p n (includeC p f)).sf x| ≤ ∫ y, |f y| * K y ∂skyMeasure := by
    rw [average_integral]
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nonneg n x _), K, poly_apply] using
      (norm_integral_le_integral_norm (μ := skyMeasure) (fun y => f y * kernel n (pt x) (pt y)))
  have hn : 0 ≤ (∫ y, |f y| ^ p.val * K y ∂skyMeasure) :=
    integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hk _)
  refine (Real.rpow_le_rpow (abs_nonneg _) (ht.trans h) hp.le).trans_eq ?_
  rw [← Real.rpow_mul hn, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  rfl

lemma average_continuous_bound (f : SF) :
    ‖includeC p (average p n (includeC p f)).sf‖ ≤ ‖includeC p f‖ := by
  let Q (x y : Sph) := |f y| ^ p.val * kernel n (pt x) (pt y)
  have hp := pos p
  have hf : Continuous (fun x => |f x| ^ p.val) :=
    f.continuous.abs.rpow_const fun _ => .inr hp.le
  have hcont : Continuous (uncurry Q) := (hf.comp continuous_snd).mul (Mollifier.continuous n)
  have hQ : Integrable (uncurry Q) (skyMeasure.prod skyMeasure) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ : (∫ x, ∫ y, Q x y ∂skyMeasure ∂skyMeasure) =
      ∫ y, |f y| ^ p.val ∂skyMeasure := by
    rw [integral_integral_swap hQ]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Q, integral_const_mul, comm n _ (pt y), mass, mul_one]
  rw [norm_includeC_real, norm_includeC_real]
  have h₂ : Integrable (fun x => |(average p n (includeC p f)).sf x| ^ p.val) skyMeasure :=
    int_power (average p n (includeC p f)).sf.continuous.abs hp.le
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    ((integral_mono h₂ hQ.integral_prod_left (weighted p n f)).trans_eq h₁) (by positivity)

theorem contraction (u : Space p ℝ) : ‖includeC p (average p n u).sf‖ ≤ ‖u‖ := by
  have h : DenseRange (includeC p (E := ℝ)) :=
    ContinuousMap.toLp_denseRange ℝ skyMeasure ℝ (order_ne_top p)
  exact h.induction_on u
    (isClosed_le (((includeC p).continuous.comp (average_cont p n)).norm) continuous_norm)
    (average_continuous_bound p n)

theorem strong (u : Space p ℝ) :
    Tendsto (fun j => includeC p (average p j u).sf) atTop (𝓝 u) := by
  have hd : DenseRange (includeC p (E := ℝ)) :=
    ContinuousMap.toLp_denseRange ℝ skyMeasure ℝ (order_ne_top p)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f,hf⟩ := hd.exists_dist_lt u (show 0 < ε/3 by positivity)
  have ht := ((includeC p).continuous.tendsto _).comp (uniform p f)
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with j hj
  let T (u : Space p ℝ) := includeC p (average p j u).sf
  have hb : dist (T u) (T (includeC p f)) ≤ dist u (includeC p f) := by
    rw [dist_eq_norm, dist_eq_norm]
    unfold T
    rw [← map_sub, ← average_sub]
    exact contraction p j _
  change dist (T (includeC p f)) (includeC p f) < ε/3 at hj
  change dist (T u) u < ε
  rw [dist_comm u _] at hf
  linarith [dist_triangle (T u) (T (includeC p f)) (includeC p f),
    dist_triangle (T u) (includeC p f) u, dist_comm u (includeC p f)]

end Mollifier

variable {p : Index} {u : Space p ℝ} {v : Derivatives p}

theorem Weak.approximate (h : Weak p u v) :
    Tendsto (fun n => (includeC p (Mollifier.average p n u).sf,
      gradient p (Mollifier.average p n u).c1)) atTop (𝓝 (u,v)) := by
  refine (Mollifier.strong p u).prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  simp only [gradient, Mollifier.average_rot p _ h]
  exact Mollifier.strong p (v i)

theorem Weak.lp (h : Weak p u v) : LpGraph p u v :=
  isClosed_closure.mem_of_tendsto h.approximate
    (.of_forall fun n => subset_closure ⟨Mollifier.average p n u, rfl⟩)

/-- Equivalence of the smooth graph completion and distributional derivatives.
Only smooth polynomial tests are needed in the constructive direction. -/
theorem weak_iff_lp : Weak p u v ↔ LpGraph p u v := by
  refine ⟨Weak.lp, fun h => ?_⟩
  obtain ⟨f,⟨rfl,hf⟩,_⟩ := h.representative
  exact hf.distributional

theorem graph_c1 (p : Index) {F : V3 → ℝ} (hF : ContDiff ℝ 1 F) :
    Graph p (trace F hF.continuous) (gradient p hF) := by
  apply graph_iff_lp.mpr
  apply Weak.lp
  intro i G
  simp only [gradient, pair_includeC]
  exact rotD_skew i hF G.c1

end

end NullPenrose.Uniformization.Sobolev
