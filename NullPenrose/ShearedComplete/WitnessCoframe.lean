module

public import NullPenrose.ShearedComplete.FittedMomentumCone
public import NullPenrose.ShearedComplete.ShearedMomentum

/-!
# A simultaneous sheared witness as an ambient graph coframe

The profile depends on the squared impact through a compact moment. We differentiate it
under the integral, then realize the adjugate on the ambient sky. The coframe and all its
angular derivatives are defined through the zeros of the impact field.
-/

@[expose] public section

namespace NullPenrose.ShearedComplete.ShearedWitness

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.RayFamily
open NullPenrose.ShearedComplete.Diag NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum
open NullPenrose.NonzeroImpactWitness (bε e3 hx Yb Yb_nVec Yb_lt Yb_nonneg
  contDiff_hx contDiff_bε htan_bε nVec_two fderiv_bε dot_e3 e3_dot)

/-- Compact-interval formula with the radial variable clamped for differentiation. -/
lemma Ap_compact (a y : ℝ) :
    Ap a y = ∫ s in Ioc (0:ℝ) 1, kapC a y s * pp s := by
  rw [Ap, integral_compact (fun _ hs => by rw [pp_tail hs.le, mul_zero]),
    intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hs => by
    rw [kapC, max_eq_left hs.1.le]
    rfl

/-- Continuous differentiability of the moment on the whole subcritical parameter set. -/
theorem contDiffOn_Ap {a : ℝ} (ha : 0 < a) : ContDiffOn ℝ 1 (Ap a) (YD a) := by
  let f (y s : ℝ) := kapC a y s * pp s
  have hc : ContinuousOn (Function.uncurry f) (YD a ×ˢ Icc (0:ℝ) 1) :=
    ((continuousOn_kapC ha).mono (prod_mono_right (subset_univ _))).mul
      (continuous_pp.comp continuous_snd).continuousOn
  have hd : ∀ y ∈ YD a, ∀ s, HasDerivAt (fun z => f z s) (kap'C a y s * pp s) y :=
    fun _ hy s => (hasDerivAt_kap ha hy (le_max_right s 0)).mul_const _
  let df (y s : ℝ) := fderiv ℝ (fun z => f z s) y
  have hd' : ContinuousOn (Function.uncurry df) (YD a ×ˢ univ) := by
    refine continuousOn_clm_apply.mpr (fun v => ?_)
    have hh := (((continuousOn_kap'C ha).mul (continuous_pp.comp continuous_snd).continuousOn))
    refine ((continuousOn_const (c := v)).mul hh).congr ?_
    intro p hp
    change fderiv ℝ (fun z => f z p.2) p.1 v = _
    rw [(hd p.1 hp.1 p.2).hasFDerivAt.fderiv]
    rfl
  have hder : ∀ y ∈ YD a, HasFDerivAt (Ap a) (∫ s in Ioc (0:ℝ) 1, df y s) y := by
    intro y hy
    rw [show Ap a = fun t => ∫ s in Ioc (0:ℝ) 1, f t s from funext (Ap_compact a)]
    refine hasFDerivAt_integral_of_continuousOn_fderiv (F := f) ((isOpen_YD a).mem_nhds hy)
      isCompact_Icc measurableSet_Ioc measure_Ioc_lt_top.ne Ioc_subset_Icc_self hc ?_
      (hd'.mono (prod_mono_right (subset_univ _)))
    exact fun s _ z hz => (hd z hz s).differentiableAt.differentiableWithinAt
  change ContDiffOn ℝ (0 + 1) (Ap a) (YD a)
  rw [contDiffOn_succ_iff_deriv_of_isOpen (isOpen_YD a)]
  refine ⟨fun y hy => (hder y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hf : Continuous (Function.uncurry fun y : YD a => fun s : ℝ => df y.val s) :=
    hd'.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property, trivial⟩)
  have hi : Continuous fun y : YD a => ∫ s in Ioc (0:ℝ) 1, df y.val s := by
    simp_rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1
  rw [contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
  exact (hi.clm_apply (continuous_const (y := (1:ℝ)))).congr
    fun y => (hder y.val y.property).hasDerivAt.deriv.symm

lemma κSky_pos_den (x : V3) : 0 < Ap 1 (Yb (1 / 4) x) :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 24) (Ap_ge (Yb_nonneg _ x) (Yb_lt hε x))

lemma contDiff_κSky : ContDiff ℝ 1 κSky := by
  have hY : ContDiff ℝ 1 (Yb (1 / 4)) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_hx.pow 2))
  exact contDiff_const.div ((contDiffOn_Ap one_pos).comp_contDiff hY Yb_YD)
    fun x => (κSky_pos_den x).ne'

lemma dκSky_orth {x v : V3} (hunit : x ⬝ᵥ x = 1) (ht : v ⬝ᵥ x = 0) (hv : v 2 = 0) :
    fderiv ℝ κSky x v = 0 := by
  have hxy := hasDerivAt_hx_tangent hunit ht
  have hy : HasDerivAt (fun t : ℝ => Yb (1 / 4) (x + t • v)) 0 0 := by
    refine ((((hxy.fun_pow 2).const_sub 1).const_mul ((1 / 4 : ℝ) ^ 2))).congr_deriv ?_
    simp [hv]
  have hd := ((contDiffOn_Ap one_pos).differentiableOn one_ne_zero _ (Yb_YD x)).differentiableAt
    ((isOpen_YD _).mem_nhds (Yb_YD x))
  have hk := (hasDerivAt_const (0:ℝ) κ0).div
    (hd.hasDerivAt.comp_of_eq (0:ℝ) hy (by simp)) (by simpa using (κSky_pos_den x).ne')
  have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have h := (contDiff_κSky.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) hγ (by simp)
  exact (h.unique hk).trans (by simp)


/-! ## Ambient adjugate -/

/-- The compact perturbation of the adjugate of `E` before its radial weight. -/
def shape (x : V3) : Endo :=
  κSky x • ((dotCLM (bW x)).smulRight (bW x) -
    (bW x ⬝ᵥ bW x) • ContinuousLinearMap.id ℝ V3)

lemma shape_apply (x v : V3) :
    shape x v = κSky x • ((bW x ⬝ᵥ v) • bW x - (bW x ⬝ᵥ bW x) • v) := by
  rw [dotProduct_comm (bW x) v]
  rfl

lemma contDiff_shape : ContDiff ℝ 1 shape := by
  have hb : ∀ i, ContDiff ℝ 1 (fun x => bW x i) := fun i =>
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp hb1
  have hy : ContDiff ℝ 1 (fun x => bW x ⬝ᵥ bW x) := by
    simp only [dot3]
    exact (((hb 0).mul (hb 0)).add ((hb 1).mul (hb 1))).add ((hb 2).mul (hb 2))
  refine contDiff_clm_apply_iff.mpr (fun v => ?_)
  simp only [shape_apply]
  exact contDiff_κSky.smul ((((dotCLM v).contDiff.comp hb1).smul hb1).sub
    (hy.smul contDiff_const))

def deviation (s : ℝ) (x : V3) : Endo := (1 - s) • shape x

lemma deviation_regular : Regular univ deviation := by
  have hh : Regular univ (fun _ => shape) :=
    ⟨(contDiff_shape.continuous.comp continuous_fst).continuousOn, fun _ x _ =>
      contDiff_shape.differentiable one_ne_zero x,
      ((contDiff_shape.continuous_fderiv one_ne_zero).comp continuous_fst).continuousOn⟩
  exact hh.weight (T := fun _ => 1) contDiff_const

lemma witness_frame (ω : ℝ × ℝ) (s : ℝ) :
    frame (witness.ray ω) s = !![h ω s, 0; 0, σ ω s] := by
  have hD := witness.isDiag ω
  ext i j
  fin_cases i <;> fin_cases j
  · change (witness.ray ω).x s 0 = h ω s
    rw [hD.x0, h, μSky_nVec]
    rfl
  · exact hD.x1 s
  · exact hD.y0 s
  · exact hD.y1 s

lemma bW_hat (θ φ : ℝ) : bW (nVec θ φ) = Real.sqrt (sqS bW θ φ) • ehat bW θ φ 0 :=
  b_eq_adapted (htan_bε _) θ φ

lemma shape_hat (θ φ : ℝ) :
    shape (nVec θ φ) (ehat bW θ φ 0) = 0 ∧
    shape (nVec θ φ) (ehat bW θ φ 1) =
      -μSky (nVec θ φ) • ehat bW θ φ 1 := by
  simp only [shape_apply, μSky, bW_hat θ φ, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ehat_dot, ↓reduceIte, zero_ne_one, mul_one, mul_zero,
    smul_smul, sub_self, smul_zero, neg_smul]
  simp [smul_smul]

lemma shape_normal (θ φ : ℝ) :
    shape (nVec θ φ) (nVec θ φ) = -μSky (nVec θ φ) • nVec θ φ := by
  rw [shape_apply, show bW (nVec θ φ) ⬝ᵥ nVec θ φ = 0 from htan_bε _ _ (nVec_dot_self _ _)]
  simp only [μSky, zero_smul, zero_sub, smul_neg, smul_smul, neg_smul]

lemma inner_shape {s : ℝ} (hs : s ≤ 1) (x : V3) :
    innerMap uW (fun _ => 1) deviation s x =
      (s + uW x) • ContinuousLinearMap.id ℝ V3 + pp s • shape x := by
  rw [innerMap, deviation, smul_smul, pp_eq hs, sq]

lemma witness_realize (ω : ℝ × ℝ) (s : ℝ) (hs : s ≤ 1) :
    Represents (ehat bW ω.1 ω.2) (nVec ω.1 ω.2)
      (innerMap uW (fun _ => 1) deviation s (nVec ω.1 ω.2)) (frame (witness.ray ω) s) := by
  rw [inner_shape hs, witness_frame]
  have hh := shape_hat ω.1 ω.2
  have hv : ∀ i, nVec ω.1 ω.2 ⬝ᵥ ehat bW ω.1 ω.2 i = 0 :=
    fun i => (dotProduct_comm _ _).trans (ehat_tan _ _ _ _)
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block, adj, hh.1, hh.2, add_dotProduct, smul_dotProduct, ehat_dot, h, ph, σ]
    ring
  · intro i
    simp [shape_normal, add_dotProduct, smul_dotProduct, hv]
  · intro i
    fin_cases i <;> simp [hh.1, hh.2, add_dotProduct, smul_dotProduct, ehat_tan]

/-- One common ambient coframe supplies all rays of the fitted witness. -/
def graphCoframe : GraphCoframe where
  a := 1
  b := bW
  hb := contDiff_bε _
  htan := htan_bε _
  u := uW
  T := fun _ => 1
  hu := contDiff_uW
  hT := contDiff_const
  D := deviation
  U := univ
  hU _ _ := univ_mem
  hD := deviation_regular
  ray := witness.ray
  aligned _ := ⟨rfl, rfl, rfl⟩
  radius _ := rfl
  graph _ := rfl
  realize ω s hs := witness_realize ω s hs.2


/-! ## The angular derivative at fixed affine parameter -/

lemma bW_hat_one (θ φ : ℝ) : ehat bW θ φ 1 2 = 0 := by
  have hv : bW (nVec θ φ) ⬝ᵥ ehat bW θ φ 1 = 0 := by
    rw [bW_hat, smul_dotProduct, ehat_dot]
    simp
  have hn := (dotProduct_comm _ _).trans (ehat_tan bW θ φ 1)
  change bε (1 / 4) (nVec θ φ) ⬝ᵥ _ = 0 at hv
  rw [bε, smul_dotProduct, sub_dotProduct, smul_dotProduct, hn, e3_dot] at hv
  simp only [smul_eq_mul] at hv
  linarith

lemma dbW_hat (θ φ : ℝ) (i j : Fin 2) :
    fderiv ℝ bW (nVec θ φ) (ehat bW θ φ j) ⬝ᵥ ehat bW θ φ i =
      -(1 / 4 * cos θ) * (if j = i then 1 else 0) := by
  have hn := (dotProduct_comm _ _).trans (ehat_tan bW θ φ i)
  rw [show bW = bε (1/4) from rfl, fderiv_bε, smul_dotProduct, neg_dotProduct, add_dotProduct,
    smul_dotProduct, smul_dotProduct, hn, ehat_dot, nVec_two]
  simp only [smul_eq_mul]
  ring

lemma dshape_dot (x v p q : V3) :
    (fderiv ℝ shape x v) p ⬝ᵥ q =
    fderiv ℝ κSky x v * ((bW x ⬝ᵥ p) * (bW x ⬝ᵥ q) - (bW x ⬝ᵥ bW x) * (p ⬝ᵥ q)) +
      κSky x * ((fderiv ℝ bW x v ⬝ᵥ p) * (bW x ⬝ᵥ q) +
      (bW x ⬝ᵥ p) * (fderiv ℝ bW x v ⬝ᵥ q) -
      (2 * (fderiv ℝ bW x v ⬝ᵥ bW x)) * (p ⬝ᵥ q)) := by
  have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V3 → E}
      (hf : ContDiff ℝ 1 f) : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
    (hf.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hγ (by simp)
  have hp := hasDerivAt_const (0:ℝ) p
  have hq := hasDerivAt_const (0:ℝ) q
  have hb := hd hb1
  have hh := (hd contDiff_κSky).mul
    (((hasDerivAt_dot hb hp).mul (hasDerivAt_dot hb hq)).sub
      ((hasDerivAt_dot hb hb).mul_const (p ⬝ᵥ q)))
  have hh' := hasDerivAt_dot ((hd contDiff_shape).clm_apply hp) hq
  have h : (fun t : ℝ => shape (x + t • v) p ⬝ᵥ q) =
      fun t => κSky (x + t • v) * ((bW (x + t • v) ⬝ᵥ p) * (bW (x + t • v) ⬝ᵥ q) -
        (bW (x + t • v) ⬝ᵥ bW (x + t • v)) * (p ⬝ᵥ q)) := by
    funext t
    simp only [shape_apply, smul_dotProduct, sub_dotProduct, smul_eq_mul]
  rw [h] at hh'
  have he := hh'.unique hh
  simpa only [Pi.sub_apply, Pi.mul_apply, zero_smul, add_zero, map_zero, zero_add,
    two_mul, dotProduct_zero, dotProduct_comm (bW x) (fderiv ℝ bW x v)] using he

lemma slope_orth (ω : ℝ × ℝ) :
    graphCoframe.slopeU ω 1 = 0 ∧ fderiv ℝ κSky (nVec ω.1 ω.2) (ehat bW ω.1 ω.2 1) = 0 := by
  constructor
  · change fderiv ℝ uW (nVec ω.1 ω.2) (ehat bW ω.1 ω.2 1) = 0
    rw [fderiv_uW_angular (nVec_dot_self _ _) (ehat_tan _ _ _ _), bW_hat_one, zero_mul]
  · exact dκSky_orth (nVec_dot_self _ _) (ehat_tan _ _ _ _) (bW_hat_one _ _)

/-- The transverse component of the angular derivative vanishes. -/
lemma shape_L (ω : ℝ × ℝ) :
    L (jet (ehat bW ω.1 ω.2) (nVec ω.1 ω.2) shape) =
      ![κSky (nVec ω.1 ω.2) * -(1 / 4 * cos ω.1) * Real.sqrt (sqS bW ω.1 ω.2), 0] := by
  funext i
  have hb := bW_hat ω.1 ω.2
  fin_cases i <;>
    simp [L, jet, adj, block, dshape_dot, (slope_orth ω).2, hb, dotProduct_smul,
      smul_dotProduct, ehat_dot, dbW_hat]
  ring

lemma graph_d (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    graphCoframe.d ω s i = graphCoframe.outerJet ω i +
      pp s • jet (ehat bW ω.1 ω.2) (nVec ω.1 ω.2) shape i := by
  change (if s ≤ 1 then graphCoframe.innerJet ω s else graphCoframe.outerJet ω) i = _
  rcases le_or_gt s 1 with hs|hs
  · rw [ite_eq_left hs]
    change jet (ehat bW ω.1 ω.2) (nVec ω.1 ω.2) (innerMap uW (fun _ => 1) deviation s) i = _
    rw [show innerMap uW (fun _ => 1) deviation s =
        (outerMap uW s + pp s • shape) from funext (inner_shape hs)]
    have hd : DifferentiableAt ℝ (outerMap uW s) (nVec ω.1 ω.2) :=
      graphCoframe.dout.differentiableAt
    have hp := (contDiff_shape.differentiable one_ne_zero (nVec ω.1 ω.2))
    rw [← graphCoframe.outerJet_eq ω s]
    change jet _ _ _ _ = jet (ehat bW ω.1 ω.2) (nVec ω.1 ω.2) (outerMap uW s) i + _
    rw [jet, fderiv_add hd (hp.const_smul _), fderiv_const_smul hp, add_apply, smul_apply,
      block_add, block_smul]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [jet, adj] <;> ring
  · rw [ite_eq_right hs.not_ge, pp_tail hs.le, zero_smul, add_zero]


def along (ω : ℝ × ℝ) : ℝ := graphCoframe.slopeU ω 0
def extra (ω : ℝ × ℝ) : ℝ :=
  κSky (nVec ω.1 ω.2) * -(1 / 4 * cos ω.1) * Real.sqrt (sqS bW ω.1 ω.2)

lemma graph_L (ω : ℝ × ℝ) (s : ℝ) :
    L (graphCoframe.d ω s) = ![along ω + pp s * extra ω, 0] := by
  have hh := shape_L ω
  have hl := congrFun hh 0
  have hr := congrFun hh 1
  simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hl hr
  funext i
  fin_cases i <;> simp [L, graph_d, GraphCoframe.outerJet, (slope_orth ω).1, along, extra]
  · linear_combination pp s * hl
  · linear_combination pp s * hr

lemma graph_differentiable (ω : ℝ × ℝ) (s : ℝ) (i j k : Fin 2) :
    DifferentiableAt ℝ (fun t => graphCoframe.d ω t i j k) s := by
  have hp : DifferentiableAt ℝ pp s := (ZeroImpact.hasDerivAt_hm_sq s).differentiableAt
  simp only [graph_d, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).add (hp.mul_const _)

end

end NullPenrose.ShearedComplete.ShearedWitness
