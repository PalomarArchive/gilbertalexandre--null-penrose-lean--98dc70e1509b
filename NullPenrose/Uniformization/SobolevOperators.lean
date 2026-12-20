module

public import NullPenrose.Uniformization.Morrey

/-!
# Multiplication and separation on the sky Sobolev graph

The angular derivatives take values in `Lp`, which embeds into the
real Hilbert space `L²` because the underlying measure is a probability
measure. Pairing there against traces of ambient `C¹` functions
separates the derivatives. In particular the graph closure will
not introduce additional choices of weak derivative.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon
open scoped ENNReal

variable (p : Index)

abbrev Hilbert := Lp ℝ 2 skyMeasure

/-- Inclusion into `L²` without choosing a new representative. -/
def toTwo : Space p ℝ →L[ℝ] Hilbert :=
  LinearMap.mkContinuous
    ({ toFun u := ⟨u.val, Lp.antitone (order_ge_two p) u.prop⟩
       map_add' _ _ := rfl
       map_smul' _ _ := rfl } : Space p ℝ →ₗ[ℝ] Hilbert)
    1 (fun u => by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_le_eLpNorm_of_exponent_le (order_ge_two p)))

lemma toTwo_apply (u : Space p ℝ) : (toTwo p u : Sph → ℝ) = u := rfl

lemma toTwo_injective : Injective (toTwo p) := fun _ _ h => Subtype.ext (congrArg (fun u : Hilbert => u.val) h)

lemma toTwo_includeC (f : SF) :
    toTwo p (includeC p f) = ContinuousMap.toLp 2 skyMeasure ℝ f := rfl

/-- Continuous multiplication of a derivative by an undifferentiated factor. -/
def left : SF →L[ℝ] Space p ℝ →L[ℝ] Space p ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL skyMeasure ∞ (order p) (order p)).comp
    (ContinuousMap.toLp ∞ skyMeasure ℝ)

lemma left_ae (f : SF) (u : Space p ℝ) :
    (left p f u : Sph → ℝ) =ᵐ[skyMeasure] fun x => f x * u x := by
  have h : (ContinuousMap.toLp ∞ skyMeasure ℝ f : Sph → ℝ) =ᵐ[skyMeasure] f :=
    ContinuousMap.coeFn_toLp skyMeasure f
  unfold left
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := order p)
    (ContinuousMap.toLp ∞ skyMeasure ℝ f) u, h] with x hx h'
  rw [hx, h']
  rfl

lemma left_norm (f : SF) (u : Space p ℝ) : ‖left p f u‖ ≤ ‖f‖ * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [left_ae p f u] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)

lemma left_includeC (f g : SF) :
    left p f (includeC p g) = includeC p (f * g) := by
  apply Lp.ext
  filter_upwards [left_ae p f (includeC p g), includeC_ae p g, includeC_ae p (f*g)]
    with x hx h₁ h₂
  rw [hx, h₁, h₂]
  rfl

lemma dense_tests : Dense (c1Alg : Set SF) := by
  rw [dense_iff_closure_eq]
  change (c1Alg.topologicalClosure : Set SF) = univ
  rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints c1Alg c1Alg_separates]
  rfl

lemma hilbert_separation {v : Hilbert}
    (h : ∀ H : V3 → ℝ, ∀ hH : ContDiff ℝ 1 H,
      inner ℝ (ContinuousMap.toLp 2 skyMeasure ℝ (trace H hH.continuous)) v = 0) : v = 0 := by
  let L := ContinuousMap.toLp (E := ℝ) 2 skyMeasure ℝ
  have h₁ : (fun f : SF => inner ℝ (L f) v) = fun _ => 0 := by
    refine Continuous.ext_on dense_tests (L.continuous.inner continuous_const) continuous_const ?_
    rintro f ⟨H, hH, he⟩
    have he' : f = trace H hH.continuous := ContinuousMap.ext he
    rw [he']
    exact h H hH
  have hd : DenseRange L := ContinuousMap.toLp_denseRange ℝ skyMeasure ℝ (by simp)
  have h₂ : (fun w : Hilbert => inner ℝ w v) = fun _ => 0 :=
    hd.equalizer (continuous_id.inner continuous_const) continuous_const h₁
  exact inner_self_eq_zero.mp (congrFun h₂ v)

/-- The pairing of a weak derivative and a continuous scalar. -/
def pair (u : Space p ℝ) (g : SF) :=
  inner ℝ (ContinuousMap.toLp 2 skyMeasure ℝ g) (toTwo p u)

lemma pair_includeC (f g : SF) :
    pair p (includeC p f) g = ∫ x, f x * g x ∂skyMeasure := by
  rw [pair, toTwo_includeC, MeasureTheory.ContinuousMap.inner_toLp]
  simp

lemma pair_continuous (g : SF) : Continuous fun u => pair p u g :=
  continuous_const.inner (toTwo p).continuous

theorem separation {u v : Space p ℝ}
    (h : ∀ H : V3 → ℝ, ∀ hH : ContDiff ℝ 1 H,
      pair p u (trace H hH.continuous) = pair p v (trace H hH.continuous)) : u = v := by
  apply toTwo_injective p
  apply sub_eq_zero.mp
  apply hilbert_separation
  intro H hH
  rw [inner_sub_right]
  exact sub_eq_zero.mpr (h H hH)

end

end NullPenrose.Uniformization.Sobolev
