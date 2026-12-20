module

public import NullPenrose.Uniformization.SobolevOperators

/-!
# The closed graph of the rotational derivatives

The graph is the closure of smooth ambient traces with their three
rotational derivatives in `C(S²) × (Lᵖ)³`. Skew integration passes
to this closure and proves uniqueness. The product rule and the
Morrey estimate pass to the same graph.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon

/-- An ambient smooth scalar. -/
structure Smooth where
  val : V3 → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) val

lemma Smooth.c1 (F : Smooth) : ContDiff ℝ 1 F.val := F.smooth.of_le (by simp)

def Smooth.sf (F : Smooth) : SF := trace F.val F.c1.continuous

lemma Smooth.sf_apply (F : Smooth) (x : Sph) : F.sf x = F.val (pt x) := rfl

def Smooth.rotate (F : Smooth) (i : Fin 3) : Smooth :=
  ⟨rotD i F.val, rotD_smooth i F.smooth⟩

variable (p : Index)

abbrev Jet := SF × Derivatives p

def jet (F : Smooth) : Jet p := (F.sf, gradient p F.c1)

def Graph (f : SF) (u : Derivatives p) : Prop := (f,u) ∈ closure (range (jet p))

theorem graph_closed : IsClosed {z : Jet p | Graph p z.1 z.2} := isClosed_closure

lemma graph_smooth (F : Smooth) : Graph p F.sf (gradient p F.c1) :=
  subset_closure (mem_range_self F)

lemma graph_const (c : ℝ) : Graph p (ContinuousMap.const Sph c) 0 := by
  let F : Smooth := ⟨fun _ => c, contDiff_const⟩
  have hg : gradient p F.c1 = 0 := by
    funext i
    have he : angular F.c1 i = 0 := by
      ext x
      rw [angular_apply, rotD]
      simp [F]
    change includeC p (angular F.c1 i) = 0
    rw [he, map_zero]
  exact hg ▸ graph_smooth p F

/-- The derivative in the scalar product rule. -/
def productD (f g : SF) (u v : Derivatives p) : Derivatives p :=
  fun i => left p f (v i) + left p g (u i)

lemma productD_norm (f g : SF) (u v : Derivatives p) :
    ‖productD p f g u v‖ ≤ ‖f‖ * ‖v‖ + ‖g‖ * ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (left_norm p f (v i)).trans (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm v i) (norm_nonneg _))
  · exact (left_norm p g (u i)).trans (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm u i) (norm_nonneg _))

def productJet (z : Jet p × Jet p) : Jet p :=
  (z.1.1 * z.2.1, productD p z.1.1 z.2.1 z.1.2 z.2.2)

lemma continuous_productJet : Continuous (productJet p) := by
  refine Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_)
  unfold productD
  fun_prop

lemma jet_add (F G : Smooth) :
    jet p ⟨F.val + G.val, F.smooth.add G.smooth⟩ = jet p F + jet p G := by
  refine Prod.ext rfl ?_
  funext i
  let H : Smooth := ⟨F.val + G.val, F.smooth.add G.smooth⟩
  have he : angular H.c1 i = angular F.c1 i + angular G.c1 i :=
    ContinuousMap.ext fun y => rotD_add i F.c1 G.c1 (pt y)
  change includeC p (angular H.c1 i) = includeC p (angular F.c1 i) + includeC p (angular G.c1 i)
  rw [he, map_add]

lemma jet_smul (c : ℝ) (F : Smooth) :
    jet p ⟨c • F.val, contDiff_const.smul F.smooth⟩ = c • jet p F := by
  refine Prod.ext rfl ?_
  funext i
  let H : Smooth := ⟨c • F.val, contDiff_const.smul F.smooth⟩
  have he : angular H.c1 i = c • angular F.c1 i :=
    ContinuousMap.ext fun y => rotD_smul i F.c1 c (pt y)
  change includeC p (angular H.c1 i) = c • includeC p (angular F.c1 i)
  rw [he, map_smul]

lemma jet_mul (F G : Smooth) :
    jet p ⟨F.val * G.val, F.smooth.mul G.smooth⟩ = productJet p (jet p F, jet p G) := by
  refine Prod.ext rfl ?_
  funext i
  let H : Smooth := ⟨F.val * G.val, F.smooth.mul G.smooth⟩
  have he : angular H.c1 i = F.sf * angular G.c1 i + G.sf * angular F.c1 i := by
    ext y
    change rotD i (F.val * G.val) (pt y) = F.val (pt y) * rotD i G.val (pt y) +
      G.val (pt y) * rotD i F.val (pt y)
    rw [rotD_mul i F.c1 G.c1]
    ring
  change includeC p (angular H.c1 i) = left p F.sf (includeC p (angular G.c1 i)) +
    left p G.sf (includeC p (angular F.c1 i))
  rw [he, map_add, left_includeC, left_includeC]

variable {p} {f g : SF} {u v : Derivatives p}

theorem Graph.approximate (h : Graph p f u) :
    ∃ F : ℕ → Smooth, Tendsto (fun n => jet p (F n)) atTop (𝓝 (f,u)) := by
  obtain ⟨z, hz, hl⟩ := mem_closure_iff_seq_limit.mp h
  choose F hF using hz
  exact ⟨F, by simp only [hF]; exact hl⟩

lemma Graph.add (h : Graph p f u) (h' : Graph p g v) : Graph p (f+g) (u+v) := by
  obtain ⟨F, hF⟩ := h.approximate
  obtain ⟨G, hG⟩ := h'.approximate
  exact isClosed_closure.mem_of_tendsto (hF.add hG) (.of_forall fun n =>
    subset_closure ⟨_, jet_add p (F n) (G n)⟩)

lemma Graph.smul (h : Graph p f u) (c : ℝ) : Graph p (c • f) (c • u) := by
  obtain ⟨F, hF⟩ := h.approximate
  exact isClosed_closure.mem_of_tendsto (hF.const_smul c) (.of_forall fun n =>
    subset_closure ⟨_, jet_smul p c (F n)⟩)

lemma Graph.mul (h : Graph p f u) (h' : Graph p g v) :
    Graph p (f*g) (productD p f g u v) := by
  obtain ⟨F, hF⟩ := h.approximate
  obtain ⟨G, hG⟩ := h'.approximate
  have ht := ((continuous_productJet p).tendsto _).comp (hF.prodMk_nhds hG)
  exact isClosed_closure.mem_of_tendsto ht (.of_forall fun n =>
    subset_closure ⟨_, jet_mul p (F n) (G n)⟩)

lemma Graph.neg (h : Graph p f u) : Graph p (-f) (-u) := by simpa using h.smul (-1)

lemma Graph.sub (h : Graph p f u) (h' : Graph p g v) :
    Graph p (f-g) (u-v) := by simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Integration by parts is a closed condition on the graph. -/
theorem Graph.weak (h : Graph p f u) (i : Fin 3) {H : V3 → ℝ} (hH : ContDiff ℝ 1 H) :
    pair p (u i) (trace H hH.continuous) =
      -pair p (includeC p f) (angular hH i) := by
  obtain ⟨F, hF⟩ := h.approximate
  have ht := ((pair_continuous p (trace H hH.continuous)).tendsto _).comp
    ((tendsto_pi_nhds.mp hF.snd_nhds) i)
  have hs := (((pair_continuous p (angular hH i)).comp (includeC p).continuous).tendsto _).comp
    hF.fst_nhds
  refine tendsto_nhds_unique ht (hs.neg.congr' (.of_forall fun n => ?_))
  change -pair p (includeC p (F n).sf) (angular hH i) =
    pair p (includeC p (angular (F n).c1 i)) (trace H hH.continuous)
  rw [pair_includeC, pair_includeC]
  exact (rotD_skew i (F n).c1 hH).symm

/-- There is no residual vertical component in the closure. -/
theorem Graph.unique (h : Graph p f u) (h' : Graph p f v) : u = v := by
  funext i
  apply separation
  intro H hH
  rw [h.weak i hH, h'.weak i hH]

/-- The derivative on a classical representative agrees with its
ordinary rotational derivative. -/
theorem Graph.classical {F : V3 → ℝ} (hF : ContDiff ℝ 1 F)
    (h : Graph p (trace F hF.continuous) u) :
    u = gradient p hF := by
  funext i
  apply separation
  intro H hH
  rw [h.weak i hH, gradient, pair_includeC, pair_includeC]
  exact (rotD_skew i hF hH).symm

/-- Sharp Hölder exponent on the entire graph. -/
theorem Graph.holder (h : Graph p f u) :
    HolderPower (alpha p) f (morreyCost p * ‖u‖) := by
  obtain ⟨F, hF⟩ := h.approximate
  intro x y
  have h₁ := ((ContinuousMap.evalCLM ℝ x).continuous.tendsto f).comp hF.fst_nhds
  have h₂ := ((ContinuousMap.evalCLM ℝ y).continuous.tendsto f).comp hF.fst_nhds
  exact le_of_tendsto_of_tendsto (h₁.sub h₂).norm
    ((hF.snd_nhds.norm.const_mul (morreyCost p)).mul_const _)
    (.of_forall fun n => morrey p (F n).c1 x y)

end

end NullPenrose.Uniformization.Sobolev
