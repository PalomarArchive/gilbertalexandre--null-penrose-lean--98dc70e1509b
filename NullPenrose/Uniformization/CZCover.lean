module

public import NullPenrose.Uniformization.CZDyadic

/-!
# Compact superlevel sets and a disjoint ball estimate

Take a largest remaining ball, charge its fourfold enlargement to
the original ball, then remove all balls meeting it. The procedure
applies to arbitrary positive radii chosen at the points of a compact
set. Only a finite subcover is needed.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Calderon

noncomputable section

open MeasureTheory Set Metric Filter

variable {X : Type*} [MetricSpace X] {x y : X} {r s : ℝ}

/-- An intersecting ball of no larger radius is discarded. -/
lemma intersecting (hrs : s ≤ r) (h : ¬ Disjoint (ball x r) (ball y s)) :
    ball y s ⊆ ball x (4 * r) := by
  obtain ⟨w, hw, hw'⟩ := Set.not_disjoint_iff.mp h
  rw [mem_ball] at hw hw'
  apply ball_subset_ball'
  linarith [dist_triangle_left y x w, dist_nonneg (x := w) (y := x)]

variable {ι : Type*} (x : ι → X) (r : ι → ℝ) [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {K : Set X} {F : X → ℝ} {d : ℝ}

/-- The set on which the local right hand sides are supported. -/
def cover (s : Finset ι) : Set X := ⋃ i ∈ s, ball (x i) (r i)

omit [OpensMeasurableSpace X] [MeasurableSpace X] in
lemma cover_open (s : Finset ι) : IsOpen (cover x r s) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

omit [OpensMeasurableSpace X] [MeasurableSpace X] in
lemma cover_in {s : Finset ι} {i : ι} (hi : i ∈ s) : ball (x i) (r i) ⊆ cover x r s :=
  fun _ h => Set.mem_iUnion₂.mpr ⟨i, hi, h⟩

lemma finite_cover (hr : ∀ i, 0 < r i) (hd : 0 ≤ d)
    (hi : Integrable F μ) (hf : ∀ y, 0 ≤ F y)
    (hl : ∀ i, d * μ.real (K ∩ ball (x i) (4 * r i)) ≤ ∫ y in ball (x i) (r i), F y ∂μ)
    (s : Finset ι) :
    d * μ.real (K ∩ cover x r s) ≤ ∫ y in cover x r s, F y ∂μ := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs, cover]
    obtain ⟨i, hi', hmax⟩ := s.exists_max_image r hs
    let B (j) := ball (x j) (r j)
    let t := s.filter fun j => Disjoint (B i) (B j)
    have hsub : t ⊆ s := Finset.filter_subset _ _
    have hlt : t ⊂ s := by
      refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨i, hi', fun h => ?_⟩
      exact Set.disjoint_left.mp (Finset.mem_filter.mp h).2 (mem_ball_self (hr i))
        (mem_ball_self (hr i))
    have hdis : Disjoint (B i) (cover x r t) :=
      Set.disjoint_iUnion_right.mpr fun _ => Set.disjoint_iUnion_right.mpr fun hj =>
        (Finset.mem_filter.mp hj).2
    have hcover : K ∩ cover x r s ⊆ (K ∩ ball (x i) (4 * r i)) ∪ (K ∩ cover x r t) := by
      rintro y ⟨hy, hy'⟩
      obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hy'
      by_cases hd' : Disjoint (B i) (B j)
      · exact .inr ⟨hy, cover_in x r (s := t) (Finset.mem_filter.mpr ⟨hj, hd'⟩) h⟩
      · exact .inl ⟨hy, intersecting (hmax j hj) hd' h⟩
    have hmono : B i ∪ cover x r t ⊆ cover x r s := by
      refine Set.union_subset (cover_in x r hi') ?_
      intro y hy
      obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hy
      exact cover_in x r (hsub hj) h
    refine (mul_le_mul_of_nonneg_left
      ((measureReal_mono hcover).trans (measureReal_union_le _ _)) hd).trans ?_
    rw [mul_add]
    refine (add_le_add (hl i) (ih t hlt)).trans ?_
    rw [← setIntegral_union hdis (cover_open x r t).measurableSet hi.integrableOn hi.integrableOn]
    exact setIntegral_mono_set hi.integrableOn (.of_forall hf) (.of_forall fun _ => @hmono _)

theorem compact_cover (hk : IsCompact K) (hd : 0 ≤ d)
    (hi : Integrable F μ) (hf : ∀ y, 0 ≤ F y)
    (hl : ∀ y ∈ K, ∃ r > 0, d * μ.real (K ∩ ball y (4 * r)) ≤ ∫ z in ball y r, F z ∂μ) :
    d * μ.real K ≤ ∫ y, F y ∂μ := by
  have hex (y : K) : ∃ r > 0, d * μ.real (K ∩ ball (y:X) (4 * r)) ≤
      ∫ z in ball (y:X) r, F z ∂μ := hl y y.property
  choose r hr he using hex
  let U (i : K) := ball (i:X) (r i)
  have hu : K ⊆ ⋃ i, U i := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y,hy⟩, mem_ball_self (hr _)⟩
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover U (fun _ => isOpen_ball) hu
  have hs' : K ∩ cover Subtype.val r s = K := Set.inter_eq_left.mpr hs
  have h := finite_cover Subtype.val r hr hd hi hf he s
  rw [hs'] at h
  exact h.trans (setIntegral_le_integral hi (.of_forall hf))

section Levels

variable {A B D : ℝ}

/-- Local inequality from one admissible radius at each high point. -/
def BallLevels (μ : Measure X) (f g : X → ℝ) (A B D : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t > 0, ∀ x, A * t ≤ g x → ∃ r > 0,
    t ^ 2 * μ.real ({y | A * t ≤ g y} ∩ ball x (4 * r)) ≤
      B / δ ^ 2 * (∫ y in ball x r, tail (δ/2 * t) (f y) ∂μ) +
      D * δ ^ 2 * (∫ y in ball x r, tail (1/2 * t) (g y) ∂μ)

variable [CompactSpace X]

omit [IsFiniteMeasure μ] in
theorem BallLevels.global [IsProbabilityMeasure μ] {f g : X → ℝ}
    (h : BallLevels μ f g A B D) (hf : Continuous f) (hg : Continuous g)
    (hB : 0 ≤ B) (hD : 0 ≤ D) : GoodLevels μ f g A B D := by
  intro δ hδ hδ1 t ht
  let α := B / δ ^ 2
  let β := D * δ ^ 2
  let F (y : X) := α * tail (δ/2 * t) (f y) + β * tail (1/2 * t) (g y)
  have hf' := (int_tail (μ := μ) hf (δ/2 * t)).const_mul α
  have hg' := (int_tail (μ := μ) hg (1/2 * t)).const_mul β
  have hi : Integrable F μ := hf'.add hg'
  have hn (y) : 0 ≤ F y := add_nonneg (mul_nonneg (by unfold α; positivity) (tail_nonneg _ _))
    (mul_nonneg (by unfold β; positivity) (tail_nonneg _ _))
  have he : ∫ y, F y ∂μ = α * mass μ f (δ/2 * t) + β * mass μ g (1/2 * t) := by
    unfold F mass
    rw [integral_add hf' hg', integral_const_mul, integral_const_mul]
  refine le_trans (compact_cover (isClosed_le continuous_const hg).isCompact (sq_nonneg t)
    hi hn ?_) he.le
  intro x hx
  obtain ⟨r, hr, h'⟩ := h δ hδ hδ1 t ht x hx
  refine ⟨r, hr, ?_⟩
  unfold F
  rw [integral_add hf'.integrableOn hg'.integrableOn, integral_const_mul, integral_const_mul]
  exact h'

end Levels

end

end NullPenrose.Uniformization.Calderon
