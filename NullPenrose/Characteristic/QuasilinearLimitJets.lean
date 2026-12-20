module

public import NullPenrose.Characteristic.QuasilinearLimitTaylor

/-!
# Simultaneous spatial jet limits

Uniform mesh bounds on the spatial differences and their time
derivatives give cluster fields for all words. The quadratic
discrete Taylor estimate identifies each next letter with the
ordinary directional derivative.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Limit

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : MatrixField F} {f : Point × F × V → F} {v : Point → V} {a b δ : ℝ}

abbrev Arrays (F : Type*) := ∀ (N : ℕ) [NeZero N], ℝ → Grid N → F

structure Scheme (A : MatrixField F) (f : Point × F × V → F) (v : Point → V)
    (a b δ : ℝ) (U W : Arrays F) : Prop where
  interval : a < b
  positive : 0 < δ
  coefficients : Coefficients A f v
  initial : ∀ (N : ℕ) [NeZero N], U N a = 0
  derivative : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, HasDerivAt (U N) (W N t) t
  equation : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, W N t = rhs A f v t (U N t)
  uniform : ∀ k : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b,
    ∀ w : List Axis, w.length ≤ k → ∀ i,
      ‖jet w (U N t) i‖ ≤ K ∧ ‖jet w (W N t) i‖ ≤ K
  small : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, ∀ i, ‖U N t i‖ ≤ δ ∧
    ‖W N t i‖ ≤ δ ∧ ∀ j, ‖diff j (U N t) i‖ ≤ δ

def evaluate (U : Arrays F) (w : List Axis) (n : ℕ) (p : Point) :=
  jet w (U (n+1) p.1) (sample (n+1) p.2)

structure Converges (a b : ℝ) (U : Arrays F) (g : List Axis → Point → F) : Prop where
  pointwise : ∀ w (p : Point), p.1 ∈ Icc a b →
    Tendsto (fun n => evaluate U w n p) meshFilter (𝓝 (g w p))
  outside : ∀ w (p : Point), p.1 ∉ Icc a b → g w p = 0

variable {U W : Arrays F} {g : List Axis → Point → F}

theorem Scheme.extract_all [FiniteDimensional ℝ F] (H : Scheme A f v a b δ U W) :
    ∃ g, Converges a b U g := by
  have he (w : List Axis) (p : Point) : ∃ x : F,
      (p.1 ∈ Icc a b → Tendsto (fun n => evaluate U w n p) meshFilter (𝓝 x)) ∧
      (p.1 ∉ Icc a b → x = 0) := by
    by_cases hp : p.1 ∈ Icc a b
    · obtain ⟨K,_,hk⟩ := H.uniform w.length
      obtain ⟨x,hx⟩ := extract (fun n => evaluate U w n p) K
        (fun n => (hk (n+1) p.1 hp w le_rfl _).1)
      exact ⟨x,fun _ => hx,fun h => (h hp).elim⟩
    exact ⟨0,fun h => (hp h).elim,fun _ => rfl⟩
  choose g hg using he
  exact ⟨g,fun w p => (hg w p).1,fun w p => (hg w p).2⟩

theorem Scheme.jet_time (H : Scheme A f v a b δ U W)
    (N : ℕ) [NeZero N] (w : List Axis) (t : ℝ) (ht : t ∈ Icc a b) (i : Grid N) :
    HasDerivAt (fun r => jet w (U N r) i) (jet w (W N t) i) t := by
  induction w generalizing i with
  | nil => exact hasDerivAt_pi.mp (H.derivative N t ht) i
  | cons j w ih =>
    simp only [jet,diff]
    exact ((ih _).sub (ih _)).const_smul (N:ℝ)

theorem Scheme.time_lipschitz (H : Scheme A f v a b δ U W) (w : List Axis) :
    ∃ K : ℝ, 0 < K ∧ ∀ n (x : Space) t s, t ∈ Icc a b → s ∈ Icc a b →
      ‖evaluate U w n (t,x) - evaluate U w n (s,x)‖ ≤ K * ‖t-s‖ := by
  obtain ⟨K,hK,hk⟩ := H.uniform w.length
  refine ⟨K,hK,fun n x t s ht hs => ?_⟩
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => evaluate U w n (r,x)) (f' := fun r => evaluate W w n (r,x))
    (fun r hr => (H.jet_time (n+1) w r hr (sample (n+1) x)).hasDerivWithinAt)
    (fun r hr => (hk (n+1) _ hr w le_rfl _).2) hs ht

theorem Converges.periodic (L : Converges a b U g) (w : List Axis) (p : Point)
    (z : Axis → ℤ) : g w (translate p z) = g w p := by
  by_cases hp : p.1 ∈ Icc a b
  · have h := L.pointwise w (translate p z) hp
    simp only [evaluate,translate,sample_period] at h
    exact tendsto_nhds_unique h (L.pointwise _ _ hp)
  exact (L.outside w (translate p z) hp).trans (L.outside w p hp).symm

theorem Converges.zero (L : Converges a b U g) {t : ℝ} (ht : t ∈ Icc a b)
    (hz : ∀ (N : ℕ) [NeZero N], U N t = 0) (x : Space) : g [] (t,x) = 0 := by
  have h := L.pointwise [] (t,x) ht
  simp only [evaluate,jet,hz,Pi.zero_apply] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem Converges.time_lipschitz (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (w : List Axis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : Space) t s, t ∈ Icc a b → s ∈ Icc a b →
      ‖g w (t,x) - g w (s,x)‖ ≤ K * ‖t-s‖ := by
  obtain ⟨K,hK,hk⟩ := H.time_lipschitz w
  refine ⟨K,hK,fun x t s ht hs => ?_⟩
  exact le_of_tendsto ((L.pointwise w (t,x) ht).sub (L.pointwise w (s,x) hs)).norm
    (Eventually.of_forall fun n => hk n x t s ht hs)

theorem Converges.one_direction (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (w : List Axis) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc a b, ∀ (x : Space) (j : Axis) (s : ℝ),
      ‖g w (t,x + s • axis j) - g w (t,x)‖ ≤ |s| * K := by
  obtain ⟨K,hK,hk⟩ := H.uniform (w.length+1)
  refine ⟨K,hK,fun t ht x j s => ?_⟩
  refine le_of_tendsto_of_tendsto
    ((L.pointwise w (t,x + s • axis j) ht).sub (L.pointwise w (t,x) ht)).norm
    ((offset_approaches x j s).abs.mul_const K) ?_
  filter_upwards with n
  simp only [evaluate,sample_shift]
  exact one_bound (u := jet w (U (n+1) t)) (j := j)
    (fun i => (hk (n+1) t ht (j::w) (by simp) i).1) _ _

theorem Converges.taylor (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (w : List Axis) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc a b, ∀ (x : Space) (j : Axis) (s : ℝ),
      ‖g w (t,x + s • axis j) - g w (t,x) - s • g (j::w) (t,x)‖ ≤ s^2 * K := by
  obtain ⟨K,hK,hk⟩ := H.uniform (w.length+2)
  refine ⟨K,hK,fun t ht x j s => ?_⟩
  have h₁ := (L.pointwise w (t,x + s • axis j) ht).sub (L.pointwise w (t,x) ht)
  have h₂ := (offset_approaches x j s).smul (L.pointwise (j::w) (t,x) ht)
  refine le_of_tendsto_of_tendsto (h₁.sub h₂).norm (((offset_approaches x j s).pow 2).mul_const K) ?_
  filter_upwards with n
  simp only [evaluate,sample_shift,jet]
  exact two_bound (u := jet w (U (n+1) t)) (j := j) hK
    (fun i => (hk (n+1) t ht (j::j::w) (by simp) i).1) _ _

theorem Converges.spatial (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (w : List Axis) {t : ℝ} (ht : t ∈ Icc a b) (x : Space) (j : Axis) :
    HasDerivAt (fun r : ℝ => g w (t,x + r • axis j)) (g (j::w) (t,x)) 0 := by
  obtain ⟨K,hK,hk⟩ := L.taylor H w
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : ContinuousAt (fun s : ℝ => |s| * K) 0 := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (show |(0:ℝ)| * K < ε by simpa))] with s hs
  simp only [zero_smul,add_zero,sub_zero,Real.norm_eq_abs]
  exact (hk _ ht _ j s).trans (by
    simpa [mul_assoc,mul_left_comm,mul_comm,sq_abs,← sq] using
      mul_le_mul_of_nonneg_right hs.le (abs_nonneg s))

end Limit

end NullPenrose.Characteristic.Quasilinear
