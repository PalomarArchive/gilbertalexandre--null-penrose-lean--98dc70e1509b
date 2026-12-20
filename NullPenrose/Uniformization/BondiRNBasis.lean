module

public import NullPenrose.Uniformization.BondiSchwarzImpact
public import NullPenrose.Uniformization.BondiSphericalTrig

/-!
# Angular drift and longitudinal Jacobi modes in Reissner–Nordström

The regularized trigonometric functions avoid division by the impact
parameter. The two modes of the longitudinal row form a normalized
basis at infinity. The transverse row has a second electromagnetic
contribution, obtained by differentiating the radial speed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

variable {θ : Voltage} {a y r s : ℝ}

/-- The angular cosine and sine divided by the impact. -/
def Cangle (θ : Voltage) (a y r : ℝ) := cosine (y * arc θ a y r ^ 2)
def Sangle (θ : Voltage) (a y r : ℝ) := arc θ a y r * sine (y * arc θ a y r ^ 2)

lemma cosine_angle (θ : Voltage) (a d r : ℝ) :
    Cangle θ a (d^2) r = cos (d * arc θ a (d^2) r) := by
  rw [Cangle,← mul_pow,cosine_sq]

lemma sine_angle (θ : Voltage) (a d r : ℝ) :
    d * Sangle θ a (d^2) r = sin (d * arc θ a (d^2) r) := by
  rw [Sangle,← mul_pow,← mul_assoc,sine_sq]

lemma angle_norm (θ : Voltage) (a d r : ℝ) :
    Cangle θ a (d^2) r ^ 2 + d^2 * Sangle θ a (d^2) r ^ 2 = 1 := by
  rw [cosine_angle,← mul_pow, sine_angle, Real.cos_sq_add_sin_sq]

/-- Potential of the transverse row. -/
def crossTide (θ : Voltage) (a y s : ℝ) :=
  -lamY θ a y s - 2 * y * charge θ a ^ 2 / R θ a y s ^ 6

lemma crossTide_eq (θ : Voltage) (a d s : ℝ) :
    crossTide θ a (d^2) s = -lamY θ a (d^2) s -
      2 * C₀ θ a d (R θ a (d^2) s)^2 := by
  unfold crossTide C₀
  ring

variable (h : Sub θ a y)

include h

lemma D_diff (hs : 0 ≤ s) :
    HasDerivAt (fun t => D θ a y (R θ a y t))
      (crossTide θ a y s * R θ a y s + y / R θ a y s^3) s := by
  have hr := (h.pos hs).ne'
  refine (((h.g_diff hs).div (h.diff_R hs) hr).congr_deriv ?_).congr_of_eventuallyEq ?_
  · apply (div_eq_iff (pow_ne_zero 2 hr)).2
    rw [gY,g,mul_assoc (R θ a y s),← pow_two,h.D_sq hs,f_expand,g'Y,kY,k,crossTide,lamY,tidal]
    field_simp
    ring
  filter_upwards [(h.diff_R hs).continuousAt.eventually_ne hr] with t ht
  simp only [Pi.div_apply,gY,g]
  field_simp

lemma Cangle_smooth (hr : a ≤ r) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Cangle θ a p.1 p.2) (y,r) :=
  cosine_smooth.contDiffAt.comp _ (contDiffAt_fst.mul ((arc_smooth h hr).pow 2))

lemma Sangle_smooth (hr : a ≤ r) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Sangle θ a p.1 p.2) (y,r) :=
  (arc_smooth h hr).mul
    (sine_smooth.contDiffAt.comp _ (contDiffAt_fst.mul ((arc_smooth h hr).pow 2)))

lemma Cangle_ray (hs : 0 ≤ s) :
    HasDerivAt (fun t => Cangle θ a y (R θ a y t))
      (y * Sangle θ a y (R θ a y s) / R θ a y s^2) s := by
  have hp := mul_nonneg h.hy (sq_nonneg (arc θ a y (R θ a y s)))
  refine ((cosine_diff hp).comp s (((arc_ray h hs).pow 2).const_mul y)).congr_deriv ?_
  simp only [Sangle,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

lemma Sangle_ray (hs : 0 ≤ s) :
    HasDerivAt (fun t => Sangle θ a y (R θ a y t))
      (-Cangle θ a y (R θ a y s) / R θ a y s^2) s := by
  have h₀ := arc_ray h hs
  have ht := sine_smooth.differentiable (by norm_num)
  have hp := mul_nonneg h.hy (sq_nonneg (arc θ a y (R θ a y s)))
  refine (h₀.mul ((ht _).hasDerivAt.comp s ((h₀.pow 2).const_mul y))).congr_deriv ?_
  simp only [Cangle,Function.comp_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  linear_combination -1 / R θ a y s ^ 2 * sine_diff hp

/-- The pair g, g I_d. The normalization I_d' = -1/g² makes their
Wronskian equal to one. -/
def longitudinal (h : Sub θ a y) : Basis (lamY θ a y) (c θ a y) where
  U := ⟨gY θ a y,g'Y θ a y,fun _ hs => h.g_diff hs,fun _ hs => h.g'_diff hs⟩
  V := {
    val := fun s => gY θ a y s * sensitivity θ a y (R θ a y s)
    vel := fun s => g'Y θ a y s * sensitivity θ a y (R θ a y s) - 1 / gY θ a y s
    first := by
      intro s hs
      refine ((h.g_diff hs).mul (sensitivity_ray h hs)).congr_deriv ?_
      field_simp [(h.g_pos hs).ne']
      ring
    second := by
      intro s hs
      refine (((h.g'_diff hs).mul (sensitivity_ray h hs)).sub
        ((hasDerivAt_const s (1:ℝ)).div (h.g_diff hs) (h.g_pos hs).ne')).congr_deriv ?_
      ring }
  normalized := by
    intro s hs
    dsimp only
    field_simp [(h.g_pos hs).ne']
    ring
  growing := h.tends_g_c
  bounded := by
    dsimp only
    have ht := h.tends_D.mul ((sensitivity_limit h).comp h.tendsto_R)
    rw [one_mul] at ht
    refine ht.congr' (.of_forall fun t => ?_)
    change D θ a y (R θ a y t) * (R θ a y t * sensitivity θ a y (R θ a y t)) =
      (R θ a y t * D θ a y (R θ a y t)) * sensitivity θ a y (R θ a y t)
    ring

lemma Cangle_limit : Tendsto (Cangle θ a y) atTop (𝓝 1) := by
  have ht := cosine_smooth.continuous.continuousAt.tendsto.comp
    (((arc_zero h).pow 2).const_mul y)
  simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,cosine_zero]
    using! ht

lemma Sangle_limit : Tendsto (fun r => r * Sangle θ a y r) atTop (𝓝 1) := by
  have ht := sine_smooth.continuous.continuousAt.tendsto.comp
    (((arc_zero h).pow 2).const_mul y)
  have hu := (arc_limit h).mul ht
  simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sine_zero,mul_one,
    Function.comp_apply,mul_assoc,Sangle] using hu

lemma Sangle_zero : Tendsto (Sangle θ a y) atTop (𝓝 0) := by
  refine ((Sangle_limit h).div_atTop tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [ht.ne']

omit h in
lemma Cangle_offset {d : ℝ} (hd : Sub θ a (d^2)) :
    Tendsto (fun t => R θ a (d^2) t * Cangle θ a (d^2) (R θ a (d^2) t) - t)
      atTop (𝓝 (c θ a (d^2))) := by
  have ht := (((Sangle_limit hd).mul (Sangle_zero hd)).const_mul (-d^2)).div
    ((Cangle_limit hd).add_const 1) (by norm_num)
  rw [mul_zero,mul_zero,zero_div] at ht
  have hh : Tendsto (fun r => r * (Cangle θ a (d^2) r - 1)) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [(Cangle_limit hd).eventually (lt_mem_nhds zero_lt_one)] with r hr
    rw [Pi.div_apply,div_eq_iff (by positivity)]
    linear_combination -r * angle_norm θ a d r
  have hu := (hh.comp hd.tendsto_R).add hd.tendsto_c
  rw [zero_add] at hu
  refine hu.congr' (.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  ring

/-- The transverse growing solution. -/
def angularGrow (h : Sub θ a y) : Solution (crossTide θ a y) where
  val s := R θ a y s * Cangle θ a y (R θ a y s)
  vel s := D θ a y (R θ a y s) * Cangle θ a y (R θ a y s) +
    y * Sangle θ a y (R θ a y s) / R θ a y s
  first := by
    intro s hs
    refine ((h.diff_R hs).mul (Cangle_ray h hs)).congr_deriv ?_
    field_simp [(h.pos hs).ne']
  second := by
    intro s hs
    have hr := (h.pos hs).ne'
    refine (((D_diff h hs).mul (Cangle_ray h hs)).add
      (((Sangle_ray h hs).const_mul y).div (h.diff_R hs) hr)).congr_deriv ?_
    field_simp
    ring

/-- The transverse bounded solution. -/
def angularBound (h : Sub θ a y) : Solution (crossTide θ a y) where
  val s := R θ a y s * Sangle θ a y (R θ a y s)
  vel s := D θ a y (R θ a y s) * Sangle θ a y (R θ a y s) -
    Cangle θ a y (R θ a y s) / R θ a y s
  first := by
    intro s hs
    refine ((h.diff_R hs).mul (Sangle_ray h hs)).congr_deriv ?_
    field_simp [(h.pos hs).ne']
    ring
  second := by
    intro s hs
    have hr := (h.pos hs).ne'
    refine (((D_diff h hs).mul (Sangle_ray h hs)).sub
      ((Cangle_ray h hs).div (h.diff_R hs) hr)).congr_deriv ?_
    field_simp
    ring

/-- Transverse Jacobi modes normalized at null infinity. -/
def transverse {d : ℝ} (h : Sub θ a (d^2)) : Basis (crossTide θ a (d^2)) (c θ a (d^2)) where
  U := angularGrow h
  V := angularBound h
  normalized := by
    intro s hs
    apply Eq.trans _ (angle_norm θ a d (R θ a (d^2) s))
    dsimp only [angularGrow,angularBound]
    field_simp [(h.pos hs).ne']
    ring
  growing := Cangle_offset h
  bounded := (Sangle_limit h).comp h.tendsto_R

end Exterior

end NullPenrose.ShearedFit.RN
