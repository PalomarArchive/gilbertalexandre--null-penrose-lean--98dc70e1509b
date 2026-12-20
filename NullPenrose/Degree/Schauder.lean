module

public import NullPenrose.Degree.Brouwer
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Schauder fixed-point theorem

`schauder_fixedPoint`: in a real normed space, a continuous self-map `F` of a nonempty closed
convex set `C` whose image lies in a compact set `K` has a fixed point.

For `ε > 0` take a finite `ε`-net `T ⊆ F(C)` and the Schauder projection
`P_ε z = ∑_{y ∈ T} μ_y(z) y / ∑ μ_y(z)`, `μ_y(z) = max 0 (ε - ‖z - y‖)` (`schauderProj`), a
`Finset.centerMass`. It moves the points of `F(C)` by at most `ε`
(`norm_schauderProj_sub_le`) into `conv T ⊆ C`. Brouwer's theorem in the finite-dimensional span
of `T`, applied to `P_ε ∘ F` on `conv T`, gives `x ∈ C` with `‖F x - x‖ ≤ ε`
(`exists_approx_fixedPoint`); compactness of `K` and closedness of `C` let `ε → 0`.
-/

@[expose] public section

namespace NullPenrose.Degree

noncomputable section

open Set Metric Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## The Schauder projection -/

/-- The weight `max 0 (ε - ‖z - y‖)` of the net point `y` at `z`. -/
def schauderWeight (ε : ℝ) (z y : X) : ℝ := max 0 (ε - ‖z - y‖)

/-- The Schauder projection onto the convex hull of the finite set `T`. -/
def schauderProj (T : Finset X) (ε : ℝ) (z : X) : X :=
  T.centerMass (schauderWeight ε z) id

omit [NormedSpace ℝ X] in
lemma schauderWeight_nonneg (ε : ℝ) (z y : X) : 0 ≤ schauderWeight ε z y := le_max_left _ _

omit [NormedSpace ℝ X] in
lemma continuous_schauderWeight (ε : ℝ) (y : X) : Continuous fun z : X => schauderWeight ε z y :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)

omit [NormedSpace ℝ X] in
lemma sum_schauderWeight_pos {T : Finset X} {ε : ℝ} {z : X} (h : ∃ y ∈ T, ‖z - y‖ < ε) :
    0 < ∑ y ∈ T, schauderWeight ε z y := by
  obtain ⟨y, hy, hzy⟩ := h
  refine Finset.sum_pos' (fun y _ => schauderWeight_nonneg ε z y) ⟨y, hy, ?_⟩
  exact lt_max_of_lt_right (by linarith)

lemma schauderProj_mem_convexHull {T : Finset X} {ε : ℝ} {z : X} (h : ∃ y ∈ T, ‖z - y‖ < ε) :
    schauderProj T ε z ∈ convexHull ℝ (T : Set X) :=
  T.centerMass_mem_convexHull (fun y _ => schauderWeight_nonneg ε z y)
    (sum_schauderWeight_pos h) fun _ hy => hy

lemma schauderProj_mem_span (T : Finset X) (ε : ℝ) (z : X) :
    schauderProj T ε z ∈ Submodule.span ℝ (T : Set X) := by
  unfold schauderProj Finset.centerMass
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y hy =>
    Submodule.smul_mem _ _ (Submodule.subset_span hy))

lemma norm_schauderProj_sub_le {T : Finset X} {ε : ℝ} {z : X} (h : ∃ y ∈ T, ‖z - y‖ < ε) :
    ‖schauderProj T ε z - z‖ ≤ ε := by
  classical
  have hpos := sum_schauderWeight_pos h
  have hmem : schauderProj T ε z ∈ convexHull ℝ (closedBall z ε) := by
    unfold schauderProj
    rw [← Finset.centerMass_filter_ne_zero]
    refine Finset.centerMass_mem_convexHull _ (fun y _ => schauderWeight_nonneg ε z y) ?_ ?_
    · rwa [Finset.sum_filter_ne_zero]
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hne := hy.2
      show dist y z ≤ ε
      rw [dist_eq_norm, norm_sub_rev]
      by_contra hlt
      apply hne
      exact max_eq_left (by linarith [not_le.1 hlt])
  rw [(convex_closedBall z ε).convexHull_eq, mem_closedBall, dist_eq_norm] at hmem
  exact hmem

lemma continuousAt_schauderProj {T : Finset X} {ε : ℝ} {z : X} (h : ∃ y ∈ T, ‖z - y‖ < ε) :
    ContinuousAt (schauderProj T ε) z := by
  have hs : Continuous fun z => ∑ y ∈ T, schauderWeight ε z y :=
    continuous_finsetSum _ fun y _ => continuous_schauderWeight ε y
  have hv : Continuous fun z => ∑ y ∈ T, schauderWeight ε z y • id y :=
    continuous_finsetSum _ fun y _ => (continuous_schauderWeight ε y).smul continuous_const
  exact (hs.continuousAt.inv₀ (sum_schauderWeight_pos h).ne').smul hv.continuousAt

/-! ## Approximate fixed points -/

variable {C K : Set X} {F : X → X}

lemma exists_approx_fixedPoint (hCc : Convex ℝ C) (hne : C.Nonempty) (hF : ContinuousOn F C)
    (hK : IsCompact K) (hFK : MapsTo F C K) (hmaps : MapsTo F C C) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ C, ‖F x - x‖ ≤ ε := by
  set S := F '' C
  have hS : TotallyBounded S := hK.totallyBounded.subset (image_subset_iff.2 hFK)
  obtain ⟨T, hTS, hTfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hS ε hε
  set Tf := hTfin.toFinset
  have hTf : (Tf : Set X) = T := hTfin.coe_toFinset
  have hcov : ∀ x ∈ C, ∃ y ∈ Tf, ‖F x - y‖ < ε := by
    intro x hx
    have := hcover (mem_image_of_mem F hx)
    simp only [mem_iUnion, mem_ball, dist_eq_norm] at this
    obtain ⟨y, hy, hxy⟩ := this
    exact ⟨y, hTfin.mem_toFinset.2 hy, hxy⟩
  have hTC : (Tf : Set X) ⊆ C := by
    rw [hTf]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hTS hy
    exact hmaps hx
  set V := Submodule.span ℝ (Tf : Set X)
  set H := convexHull ℝ (Tf : Set X)
  have hHC : H ⊆ C := convexHull_min hTC hCc
  have hHV : H ⊆ V := convexHull_min Submodule.subset_span (Submodule.convex V)
  set KV : Set V := Subtype.val ⁻¹' H
  have hHcpt : IsCompact H := (Tf.finite_toSet).isCompact_convexHull (𝕜 := ℝ)
  have hKV : IsCompact KV :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hHcpt (by rwa [Subtype.range_coe])
  have hKVc : Convex ℝ KV := by
    simpa [KV] using (convex_convexHull ℝ (Tf : Set X)).linear_preimage V.subtype
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀, -⟩ := hcov x₀ hx₀
  have hy₀H : y₀ ∈ H := subset_convexHull ℝ _ hy₀
  have hKVne : KV.Nonempty := ⟨⟨y₀, hHV hy₀H⟩, hy₀H⟩
  set P := schauderProj Tf ε
  set G : V → V := fun v => ⟨P (F v), schauderProj_mem_span Tf ε (F v)⟩
  have hFV : ContinuousOn (fun v : V => F v) KV :=
    hF.comp continuous_subtype_val.continuousOn fun v hv => hHC hv
  have hG : ContinuousOn G KV := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    intro v hv
    exact ContinuousAt.comp_continuousWithinAt (f := fun w : V => F w) (x := v)
      (continuousAt_schauderProj (hcov v (hHC hv))) (hFV v hv)
  have hGm : MapsTo G KV KV := fun v hv => schauderProj_mem_convexHull (hcov v (hHC hv))
  obtain ⟨v, hv, hGv⟩ := brouwer_fixedPoint hKV hKVc hKVne hG hGm
  have hPv : P (F v) = v := congrArg Subtype.val hGv
  refine ⟨v, hHC hv, ?_⟩
  have := norm_schauderProj_sub_le (T := Tf) (ε := ε) (hcov v (hHC hv))
  change ‖P (F v) - F v‖ ≤ ε at this
  rw [hPv, norm_sub_rev] at this
  exact this

/-- **Schauder fixed-point theorem.** A continuous self-map of a nonempty closed convex subset `C`
of a real normed space whose image lies in a compact set has a fixed point. -/
theorem schauder_fixedPoint (hCc : Convex ℝ C) (hCcl : IsClosed C) (hne : C.Nonempty)
    (hF : ContinuousOn F C) (hmaps : MapsTo F C C) (hK : IsCompact K) (hFK : MapsTo F C K) :
    ∃ x ∈ C, F x = x := by
  have happrox : ∀ n : ℕ, ∃ x ∈ C, ‖F x - x‖ ≤ 1 / ((n : ℝ) + 1) := fun n =>
    exists_approx_fixedPoint hCc hne hF hK hFK hmaps (by positivity)
  choose x hxC hx using happrox
  obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n => hFK (hxC n)
  have hd : Tendsto (fun n => F (x (φ n)) - x (φ n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hx (φ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hxlim : Tendsto (fun n => x (φ n)) atTop (𝓝 y) := by
    have := hlim.sub hd
    simp only [Function.comp_apply, sub_sub_cancel, sub_zero] at this
    exact this
  have hyC : y ∈ C := hCcl.mem_of_tendsto hxlim (Eventually.of_forall fun n => hxC _)
  have hFlim : Tendsto (fun n => F (x (φ n))) atTop (𝓝 (F y)) :=
    (hF y hyC).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hxlim, Eventually.of_forall fun n => hxC _⟩)
  exact ⟨y, hyC, tendsto_nhds_unique hFlim hlim⟩

end

end NullPenrose.Degree
