module

public import NullPenrose.Uniformization.BondiTiltedPressure

/-!
# Decay of the optical fields on boosted levels

Unit area removes the first-order trace. The differentiated metric
expansion gives the shear at order two and the nonaffinity at order
three. Under a boost the order-zero terms in the normal connection
cancel exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

variable {α : Exponent} [S : FunctionScale α]

lemma trace3_mat (A : M) (x : Sph) : trace3 (mat A x) = Sky.tr A x := by
  rw [trace3_apply, tr_apply]
  rfl

lemma trace3_comp (A B : M) (x : Sph) :
    trace3 ((mat A x).comp (mat B x)) = Sky.tr (tensorComp A B) x := by
  rw [← trace3_mat]
  congr 1
  ext1 u
  rw [ContinuousLinearMap.comp_apply, tensorComp_mat]

def quadratic (B : End3) := trace3 (B.comp B)

lemma quadratic_cont : Continuous quadratic := by
  unfold quadratic
  fun_prop

lemma quadratic_smul (r : ℝ) (B : End3) : quadratic (r • B) = r ^ 2 * quadratic B := by
  have h : (r • B).comp (r • B) = (r ^ 2) • (B.comp B) := by
    ext1 u
    rw [ContinuousLinearMap.comp_apply, smul_apply, smul_apply, map_smul, smul_smul, sq]
    rfl
  rw [quadratic, h, map_smul, smul_eq_mul]
  rfl

lemma vanishing_trace {g : M} (hg : Covariant g) (hd : UnitArea g) (x : Sph) :
    trace3 (mat (g-round) x) =
      (-1/2) * (trace3 (mat (g-round) x) ^ 2 - quadratic (mat (g-round) x)) := by
  rw [trace3_mat, quadratic, trace3_comp, sq]
  exact congrArg (fun f : Scalar => f x) (area_trace hg hd)

variable {x : Sph} {A dA : ℝ → End3} {H : End3}

lemma derivative_tangent {g : ℝ → M}
    (h : Tendsto (fun r => r • A r) atTop (𝓝 H))
    (hf : ∀ᶠ r in atTop, A r = mat (g r - round) x ∧ Covariant (g r)) :
    H (pt x) = 0 := by
  refine tendsto_nhds_unique (tendsto_eval h (pt x)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hf] with r hr
  rw [hr.1, smul_apply, (perturbation hr.2).normal, smul_zero]

lemma derivative_tracefree {g : ℝ → M}
    (h : Tendsto (fun r => r • A r) atTop (𝓝 H))
    (hf : ∀ᶠ r in atTop, A r = mat (g r - round) x ∧ Covariant (g r) ∧ UnitArea (g r)) :
    trace3 H = 0 := by
  have ht := (trace3.continuous.tendsto H).comp h
  have hq := (quadratic_cont.tendsto H).comp h
  have h₁ := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul ((ht.pow 2).sub hq)).const_mul (-1/2)
  rw [zero_mul, mul_zero] at h₁
  refine tendsto_nhds_unique ht (h₁.congr' ?_)
  filter_upwards [hf, eventually_gt_atTop 0] with r hr hp
  have he := vanishing_trace hr.2.1 hr.2.2 x
  rw [← hr.1] at he
  simp only [Function.comp_apply, map_smul, smul_eq_mul, quadratic_smul]
  field_simp
  linear_combination -2 * he

lemma unscale {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y} {y : Y}
    (h : Tendsto (fun r => r • f r) atTop (𝓝 y)) : Tendsto f atTop (𝓝 0) := by
  have hv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul h
  rw [zero_smul] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [inv_smul_smul₀ hr.ne']

def optical (A B : End3) := (1/2 : ℝ) • ((reciprocal A).comp B)

lemma optical_mat {g b : M} (hb : Covariant b) (x : Sph) :
    optical (mat (g-round) x) (mat b x) = mat (shear g b) x := by
  ext1 u
  rw [optical, smul_apply, ContinuousLinearMap.comp_apply, shear_mat,
    reciprocal_metric (A := g) (x := x) rfl (by rw [dotProduct_comm, tangential hb])]

theorem shear_limit (h : Tendsto (fun r => r • A r) atTop (𝓝 H))
    (hd : Tendsto (fun r => r ^ 2 • dA r) atTop (𝓝 (-H))) :
    Tendsto (fun r => r ^ 2 • optical (A r) (dA r)) atTop (𝓝 ((-1/2 : ℝ) • H)) := by
  have hc : Continuous (fun p : End3 × End3 => optical p.1 p.2) := by
    unfold optical reciprocal
    fun_prop
  have hi : optical 0 (-H) = (-1/2 : ℝ) • H := by
    rw [optical, reciprocal, map_zero, sub_zero, ContinuousLinearMap.id_comp]
    module
  have hl := (hc.tendsto (0,-H)).comp ((unscale h).prodMk_nhds hd)
  change Tendsto _ _ (𝓝 (optical 0 (-H))) at hl
  rw [hi] at hl
  refine hl.congr fun r => ?_
  change optical (A r) (r^2 • dA r) = _
  rw [optical, ContinuousLinearMap.comp_smul, optical, smul_comm]

open Asymptotics

def Decays (n : ℕ) (f : ℝ → ℝ) : Prop :=
  (fun r => r ^ n * f r) =O[atTop] (fun _ => (1:ℝ))

lemma Decays.lower {n : ℕ} {f : ℝ → ℝ} (h : Decays (n+1) f) :
    Tendsto (fun r => r ^ n * f r) atTop (𝓝 0) := by
  have h₀ := (isLittleO_one_iff ℝ).mpr (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have h₁ := IsBigO.mul_isLittleO h h₀
  simp only [one_mul] at h₁
  refine ((isLittleO_one_iff ℝ).mp h₁).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [pow_succ]
  field_simp

theorem lapse_decay {σ : ℝ → End3} {j κ : ℝ → ℝ}
    (h : Tendsto (fun r => r ^ 2 • σ r) atTop (𝓝 H)) (hj : Decays 4 j)
    (he : ∀ᶠ r in atTop, κ r = r / 2 * (quadratic (σ r) + 2 * j r)) :
    Decays 3 κ := by
  have hs := ((quadratic_cont.tendsto H).comp h).isBigO_one ℝ
  refine ((hs.add (IsBigO.const_mul_left hj 2)).const_mul_left (1/2)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [he] with r hr
  simp only [hr, Function.comp_apply, quadratic_smul]
  ring

namespace Expansion
variable (S : Expansion) (O : Observer) (x : Sph)

def transformedMetric (t : ℝ) (u v : V3) :=
  ((u ⬝ᵥ v) + (graph O S.A t (pt x) u ⬝ᵥ v)) / factor O x ^ 2

theorem metric_limit {u v : V3} (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0) :
    Tendsto (fun t => t * (S.transformedMetric O x t u v -
      (fderiv ℝ O.y (pt x) u ⬝ᵥ fderiv ℝ O.y (pt x) v))) atTop
      (𝓝 ((S.H (pt x) u ⬝ᵥ v) / factor O x)) := by
  have hl := (tendsto_dot (tendsto_eval ((S.tensor x).graph_limit O) u)
    (tendsto_const_nhds (x := v))).div_const (factor O x)
  have he : factor O x ^ 2 * (fderiv ℝ O.y (pt x) u ⬝ᵥ fderiv ℝ O.y (pt x) v) =
      u ⬝ᵥ v := Boost.conformal O.unit O.t (pt_dot_self x) hu hv
  refine hl.congr fun t => ?_
  simp only [transformedMetric, graph, amplitude, smul_apply, smul_dotProduct, smul_eq_mul]
  rw [← he, level, factor]
  field_simp [(O.fpos _).ne']
  ring

def σ (r : ℝ) (y : V3) := optical (S.A (r,y)) (fderiv ℝ S.A (r,y) (1,0))

def shape (r : ℝ) (y u : V3) := r⁻¹ • u + S.σ r y u

def transformedConnection (t : ℝ) (u : V3) :=
  let y := pt x
  let r := level O t y
  S.w (r,y) ⬝ᵥ u + S.κ (r,y) * (tgrad (level O t) y ⬝ᵥ u) -
    (tgrad (level O t) y ⬝ᵥ S.shape r y u) - (O.b y ⬝ᵥ u)

lemma expansion_derivative :
    Tendsto (fun r : ℝ => r^2 • fderiv ℝ S.A (r,pt x) (1,0))
      atTop (𝓝 (-S.H (pt x))) := by
  have h := S.tensor x
  have hl := h.radial.sub h.value
  rw [zero_sub] at hl
  refine hl.congr' ?_
  filter_upwards [h.regular, eventually_gt_atTop 0] with r hr hp
  have hd : DifferentiableAt ℝ S.A (r,pt x) := by
    refine ((differentiableAt_fst.inv hp.ne').smul hr).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds
      (show (r,pt x).1 ≠ 0 from hp.ne')] with z hz
    exact (inv_smul_smul₀ (show z.1 ≠ 0 from hz) (S.A z)).symm
  rw [amplitude_derivative hd, amplitude, smul_add, one_smul, add_sub_cancel_right,
    smul_smul, sq]

theorem optical_limit :
    Tendsto (fun r : ℝ => r^2 • S.σ r (pt x)) atTop (𝓝 ((-1/2 : ℝ) • S.H (pt x))) :=
  shear_limit (A := fun r => S.A (r,pt x)) (dA := fun r => fderiv ℝ S.A (r,pt x) (1,0))
    (S.tensor x).value (S.expansion_derivative x)

lemma level_grad (t : ℝ) :
    tgrad (level O t) (pt x) = - level O t (pt x) • O.b (pt x) := by
  obtain ⟨u,v,F⟩ := CK.frame_at (pt_dot_self x)
  have he {w : V3} (hw : w ⬝ᵥ pt x = 0) : tgrad (level O t) (pt x) ⬝ᵥ w =
      (- level O t (pt x) • O.b (pt x)) ⬝ᵥ w := by
    rw [tgrad, tproj_dot_tan hw, grad_dot, level_derivative O F.hxx hw, smul_dotProduct,
      smul_eq_mul]
    ring
  conv_lhs => rw [F.decomp (tgrad _ _)]
  conv_rhs => rw [F.decomp (-_ • O.b _)]
  rw [he F.hux, he F.hvx, tgrad_tan _ _ F.hxx,
    show (- level O t (pt x) • O.b (pt x)) ⬝ᵥ pt x = 0 by
      rw [smul_dotProduct, O.btan F.hxx, smul_zero]]

theorem connection_limit (u : V3) :
    Tendsto (fun t => t * S.transformedConnection O x t u) atTop
      (𝓝 (factor O x * ((S.W (pt x) ⬝ᵥ u) - (O.b (pt x) ⬝ᵥ S.H (pt x) u) / 2))) := by
  have hw := tendsto_dot (S.connection x) (tendsto_const_nhds (x := u))
  have hκ := (S.lapse x).mul_const (O.b (pt x) ⬝ᵥ u)
  have hσ := tendsto_dot (tendsto_const_nhds (x := O.b (pt x)))
    (tendsto_eval (S.optical_limit x) u)
  have h := (((hw.sub hκ).add hσ).comp (level_tendsto O (pt x))).const_mul (factor O x)
  rw [zero_mul, sub_zero, smul_apply, dotProduct_smul, smul_eq_mul,
    show ∀ z q : ℝ, z + (-1/2) * q = z - q / 2 by intros; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, transformedConnection, level_grad, shape,
    smul_apply, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [level, factor]
  field_simp [(O.fpos _).ne']
  ring

end Expansion

end Rest

end NullPenrose.Uniformization.Bondi
