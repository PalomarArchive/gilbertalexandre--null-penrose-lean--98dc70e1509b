module

public import NullPenrose.Restart.CornerStereoCover

/-!
# Smooth weights supported in the stereographic cores
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN

def weight (i : Bool) (x : Sphere) : ℝ :=
  let t := Real.smoothTransition ((1 + 4 * x.val 2) / 2)
  if i then 1 - t else t

theorem weight_sum (x : Sphere) : weight false x + weight true x = 1 := by
  simp only [weight,Bool.false_eq_true,↓reduceIte]
  ring

theorem weight_smooth (i j : Bool) :
    ContDiff ℝ ∞ (fun y : Plane => weight i (point j y)) := by
  have hp : ContDiff ℝ ∞ (fun y : Plane => (point j y).val) :=
    ((RadialChart.chart_smooth (pole j)).comp
      (toChart.contDiff.comp (show ContDiff ℝ ∞ (fun y : Plane => ((0:ℝ),(0:ℝ),y))
        from contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))).snd.snd
  have hc := contDiff_pi.mp hp 2
  have ht : ContDiff ℝ ∞ (fun y : Plane =>
      Real.smoothTransition ((1 + 4 * (point j y).val 2) / 2)) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.add (contDiff_const.mul hc)).div_const _)
  cases i
  · exact ht
  exact contDiff_const.sub ht

theorem weight_nonneg (i : Bool) (x : Sphere) : 0 ≤ weight i x := by
  cases i
  · exact Real.smoothTransition.nonneg _
  exact sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem weight_closed (i : Bool) :
    tsupport (weight i) ⊆ {x : Sphere | -1/4 ≤ pole i * x.val 2} := by
  apply closure_minimal _ (isClosed_le continuous_const
    (continuous_const.mul (component_cont 2)))
  intro x hx
  change -1/4 ≤ pole i * x.val 2
  by_contra! h
  apply hx
  cases i
  · simp only [pole,one_mul] at h
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [pole,neg_one_mul] at h
  change 1 - Real.smoothTransition ((1 + 4 * x.val 2) / 2) = 0
  rw [Real.smoothTransition.one_of_one_le (by linarith),sub_self]

theorem weight_support (i : Bool) : tsupport (weight i) ⊆ interior (core i) := by
  intro x hx
  have h : -1/4 ≤ pole i * x.val 2 := weight_closed i hx
  have hs : x.val ⬝ᵥ x.val = 1 := x.property
  rw [dotProduct,Fin.sum_univ_three] at hs
  have hx₀ : |x.val 0| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x.val 1),sq_nonneg (x.val 2)]
  have hx₁ : |x.val 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x.val 0),sq_nonneg (x.val 2)]
  have hd : 0 < 1 + pole i * x.val 2 := by linarith
  have hw : x ∈ away i := hd.ne'
  have hq : angular i x ∈ ball 0 (3/2) := by
    rw [mem_ball,dist_pi_lt_iff (by norm_num : (0:ℝ)<3/2)]
    have hε : |pole i| = 1 := by cases i <;> norm_num [pole]
    intro j
    rw [Pi.zero_apply,Real.dist_eq,sub_zero]
    fin_cases j <;> simp [angular,abs_div,abs_mul,hε,abs_of_pos hd] <;>
      exact (div_lt_iff₀ hd).mpr (by linarith)
  refine mem_interior_iff_mem_nhds.mpr ?_
  have hm : point i '' ball 0 (3/2) ∈ 𝓝 x :=
    ((whole i).symm.isOpen_image_of_subset_source (isOpen_ball (x := (0 : Plane)) (ε := 3/2))
      (subset_univ _)).mem_nhds ⟨angular i x,hq,point_angular _ hw⟩
  exact mem_of_superset hm (image_mono ball_subset_closedBall)

end NullPenrose.Characteristic.Goursat.Chart.Stereo
