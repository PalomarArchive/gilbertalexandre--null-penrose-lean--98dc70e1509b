module

public import NullPenrose.Uniformization.SobolevContinuousGradient

/-!
# Symmetry of the weak angular Hessian

The projected Cartesian directions do not commute. Subtracting
the radial coordinate from each directional derivative gives a
skew-adjoint operator and cancels the bracket in the weak Hessian.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon
open scoped ContDiff


open CK ContinuousGradient

namespace Hessian

variable {p : Index} {F : V3 → ℝ}

def dir (i : Fin 3) (v : V3) := project v (basis i)

lemma dir_deriv (i : Fin 3) (v u : V3) :
    fderiv ℝ (dir i) v u = -(u i) • v - (v i) • u := by
  have he : dir i = fun w => basis i - coord i w • w := by
    funext w
    rw [dir, project_apply, coordinate_dot, coord_apply]
  have hd := ((coord i).hasFDerivAt (x := v)).smul (hasFDerivAt_id v)
  rw [he]
  erw [(hd.const_sub (basis i)).fderiv]
  simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, coord_apply, id_eq]
  module

lemma dir_cont (i : Fin 3) : ContDiff ℝ ∞ (dir i) := by
  unfold dir
  simp only [project_apply, coordinate_dot]
  fun_prop

lemma bracket (i j : Fin 3) (v : V3) :
    fderiv ℝ (dir j) v (dir i v) - fderiv ℝ (dir i) v (dir j v) =
      v i • dir j v - v j • dir i v := by
  have he : dir i v j = dir j v i := by
    rw [← coordinate_dot (dir i v) j, ← coordinate_dot (dir j v) i, dir, dir, project_symm]
  rw [dir_deriv, dir_deriv, he]
  abel

lemma second (h : ContDiff ℝ 2 F) (i j : Fin 3) (v : V3) :
    tangentD i (tangentD j F) v = fderiv ℝ F v (fderiv ℝ (dir j) v (dir i v)) +
      fderiv ℝ (fderiv ℝ F) v (dir i v) (dir j v) := by
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v).hasFDerivAt
  have he := ((dir_cont j).differentiable (by simp) v).hasFDerivAt
  exact congrArg (fun L : V3 →L[ℝ] ℝ => L (dir i v)) (hd.clm_apply he).fderiv

lemma skew (h : ContDiff ℝ 2 F) (i j : Fin 3) (v : V3) :
    tangentD i (tangentD j F) v - tangentD j (tangentD i F) v =
      v i * tangentD j F v - v j * tangentD i F v := by
  have hs := (h.contDiffAt (x := v)).isSymmSndFDerivAt (by simp)
  rw [second h, second h, hs (dir i v) (dir j v), add_sub_add_right_eq_sub,
    ← map_sub, bracket, map_sub, map_smul, map_smul]
  rfl

def shifted (i : Fin 3) (F : V3 → ℝ) := tangentD i F - coord i * F

lemma shifted_c1 (h : ContDiff ℝ 2 F) (i : Fin 3) : ContDiff ℝ 1 (shifted i F) :=
  (tangentD_cont i (n := 1) (h.of_le (by norm_num))).sub
    ((coord i).contDiff.mul (h.of_le (by norm_num)))

lemma symmetry (h : ContDiff ℝ 2 F) (i j : Fin 3) (v : V3) :
    tangentD i (shifted j F) v - 2 * v i * shifted j F v =
      tangentD j (shifted i F) v - 2 * v j * shifted i F v := by
  have hf := h.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hd (i j : Fin 3) : tangentD i (shifted j F) v =
      tangentD i (tangentD j F) v - ((dir i v j) * F v + v j * tangentD i F v) := by
    have hs := tangentD_cont j (n := 1) (F := F) (h.of_le (by norm_num))
    have hg := (coord j).contDiff.mul hf
    have he : tangentD i (shifted j F) v =
        tangentD i (tangentD j F) v - tangentD i (coord j * F) v :=
      congrArg (fun L : V3 →L[ℝ] ℝ => L (dir i v))
        (fderiv_sub (hs.differentiable one_ne_zero v) (hg.differentiable one_ne_zero v))
    rw [he, tangentD_mul i (coord j).contDiff hf]
    simp only [tangentD, ContinuousLinearMap.fderiv, dir, coord_apply]
  have he : dir i v j = dir j v i := by
    rw [← coordinate_dot (dir i v) j, ← coordinate_dot (dir j v) i, dir, dir, project_symm]
  rw [hd, hd, he]
  simp only [shifted, Pi.sub_apply, Pi.mul_apply, coord_apply]
  linear_combination skew h i j v

def deriv (f : ScalarAt p) (i : Fin 3) (x : Sph) :=
  weakGrad p f x i - pt x i * values f x

lemma deriv_mem (f : ScalarAt p) (i : Fin 3) : MemLp (deriv f i) 2 skyMeasure := by
  let A : SF := ⟨fun x => pt x i * values f x,
    ((coord i).continuous.comp continuous_pt).mul (values f).continuous⟩
  exact ((EuclideanSpace.proj i : Fit.E3 →L[ℝ] ℝ).comp_memLp (weakGrad p f)).sub
    (ContinuousMap.memLp skyMeasure ℝ A)

lemma parts (f : ScalarAt p) (i : Fin 3) (h : ContDiff ℝ 1 F) :
    (∫ x, F (pt x) * weakGrad p f x i ∂skyMeasure) =
      -(∫ x, values f x * (tangentD i F (pt x) - 2 * pt x i * F (pt x)) ∂skyMeasure) := by
  have he := grad_weight (asGraph f) i h
  rw [asGraph_sf] at he
  exact he

lemma anti (f : ScalarAt p) (i : Fin 3) (h : ContDiff ℝ 1 F) :
    (∫ x, F (pt x) * deriv f i x ∂skyMeasure) =
      -(∫ x, shifted i F (pt x) * values f x ∂skyMeasure) := by
  have hh : Integrable (fun x => F (pt x) * weakGrad p f x i) skyMeasure :=
    grad_weight_integrable (asGraph f) i h.continuous
  have hj : Integrable (fun x => F (pt x) * (pt x i * values f x)) skyMeasure :=
    integrable_of_cont ((h.continuous.comp continuous_pt).mul
      (((coord i).continuous.comp continuous_pt).mul (values f).continuous))
  have hd : Continuous (tangentD i F) :=
    (tangentD_cont i (n := 0) (by simpa using h)).continuous
  have hk : Integrable (fun x => values f x * (tangentD i F (pt x) - 2 * pt x i * F (pt x)))
      skyMeasure := integrable_of_cont ((values f).continuous.mul
    ((hd.comp continuous_pt).sub ((continuous_const.mul ((coord i).continuous.comp
      continuous_pt)).mul (h.continuous.comp continuous_pt))))
  simp only [deriv, mul_sub]
  rw [integral_sub hh hj, parts f i h, neg_sub_left, ← integral_add hj hk]
  congr 1
  exact integral_congr_ae (.of_forall fun x => by
    simp only [shifted, Pi.sub_apply, Pi.mul_apply, coord_apply]
    ring)

lemma inner_test {u : Sph → ℝ} (hu : MemLp u 2 skyMeasure) (f : SF) :
    inner ℝ (ContinuousMap.toLp 2 skyMeasure ℝ f) (hu.toLp u) =
      ∫ x, f x * u x ∂skyMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) skyMeasure f, hu.coeFn_toLp]
    with x hx hx'
  rw [hx, hx', Real.inner_apply]

lemma separate (p : Index) {u v : Sph → ℝ}
    (hu : MemLp u 2 skyMeasure) (hv : MemLp v 2 skyMeasure)
    (h : ∀ H : Smooth, (∫ x, H.sf x * u x ∂skyMeasure) = ∫ x, H.sf x * v x ∂skyMeasure) :
    u =ᵐ[skyMeasure] v := by
  let d := hu.toLp u - hv.toLp v
  have he : d = 0 := by
    apply hilbert_separation
    intro H hH
    let f := trace H hH.continuous
    let L := ContinuousMap.toLp (E := ℝ) 2 skyMeasure ℝ
    have hc : Continuous (fun g : SF => inner ℝ (L g) d) := L.continuous.inner continuous_const
    have ht := (hc.tendsto _).comp (Mollifier.uniform p f)
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => ?_)
    change 0 = inner ℝ (L (Mollifier.average p n (includeC p f)).sf) d
    unfold d L
    rw [inner_sub_right, inner_test hu, inner_test hv, h, sub_self]
  have he' := sub_eq_zero.mp he
  exact hu.coeFn_toLp.symm.trans ((Filter.EventuallyEq.of_eq
    (congrArg (fun w : Hilbert => (w : Sph → ℝ)) he')).trans hv.coeFn_toLp)

theorem pairing {f : ScalarAt p} {D : Fin 3 → ScalarAt p}
    (hd : ∀ᵐ x ∂skyMeasure, ∀ k, weakGrad p f x k = values (D k) x)
    (i j : Fin 3) (h : ContDiff ℝ 2 F) :
    (∫ x, F (pt x) * deriv (D j) i x ∂skyMeasure) =
      ∫ x, values f x * (tangentD j (shifted i F) (pt x) -
        2 * pt x j * shifted i F (pt x)) ∂skyMeasure := by
  rw [anti _ _ (h.of_le (by norm_num)), ← neg_eq_iff_eq_neg.mpr (parts f j (shifted_c1 h i))]
  congr 1
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  rw [hx]

/-- The Hessian is symmetric after subtracting the round connection. -/
theorem symmetry_ae {f : ScalarAt p} {D : Fin 3 → ScalarAt p}
    (hd : ∀ᵐ x ∂skyMeasure, ∀ k, weakGrad p f x k = values (D k) x) :
    ∀ᵐ x ∂skyMeasure, ∀ i j,
      weakGrad p (D j) x i - pt x i * values (D j) x =
      weakGrad p (D i) x j - pt x j * values (D i) x := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    separate p (deriv_mem _ _) (deriv_mem _ _) fun H => ?_
  have h := H.smooth.of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)
  change (∫ x, H.val (pt x) * deriv (D j) i x ∂skyMeasure) =
    ∫ x, H.val (pt x) * deriv (D i) j x ∂skyMeasure
  rw [pairing hd i j h, pairing hd j i h]
  exact integral_congr_ae (.of_forall fun x => by
    dsimp only
    rw [symmetry h])

end Hessian

end

end NullPenrose.Uniformization.Sobolev
