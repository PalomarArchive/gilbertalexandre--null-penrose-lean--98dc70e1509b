module

public import NullPenrose.Uniformization.BondiCoframeOptical
public import NullPenrose.Uniformization.BondiCoframeLimit

/-!
# Focusing and the complex Jacobi equations

The radial constraint is used in luminosity coordinates. The
determinant derivative contributes the affine acceleration, whose
shear term cancels the determinant of the normalized velocity.
The resulting complex identity uses the physical null contraction.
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

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

structure Rays (O : Observer) (D : Gauge) (S : Expansion) (T : Radiation) : Prop where
  chart : ContDiff ℝ 4 D.chart
  order : ScaledOrder 1 5 S.A
  calibrated : D.Calibrated O S
  metric : ∀ s, 0 ≤ s → ∀ x : Sph, ∀ᶠ r in 𝓝 (D.tilted O s (pt x)),
    Riemannian x (S.A (r,pt x))
  endMetric : ∀ x : Sph, ∀ᶠ r in atTop, Riemannian x (S.A (r,pt x))
  matter : ∀ s, 0 ≤ s → D.Dominant O S T s
  radial : ∀ s, 0 < s → ∀ x : Sph,
    let r := D.tilted O s (pt x)
    S.κ (r,pt x) = r / 2 * (quadratic (optical (S.A (r,pt x)) (rate S.A (r,pt x))) +
      2 * T.j (r,pt x))

namespace Rays

variable {O : Observer} {D : Gauge} {S : Expansion} {T : Radiation} (h : Rays O D S T)
variable (ω : RN.Angle) {s : ℝ}
include h

lemma normalized (hs : 0 ≤ s) : D.Normalized O S s :=
  fun x => (h.metric s hs x).self_of_nhds

lemma focus_nonnegative (hs : 0 ≤ s) : 0 ≤ D.outgoing O T s (pt (sourceAt O ω)) :=
  (D.cone O S T hs (h.normalized hs) (h.matter s hs) _).1.pos

lemma determinant (hs : 0 ≤ s) : (matrix O D S.A ω s).det = distance O D ω s ^ 2 :=
  matrix_volume O D S.A ω (h.normalized hs _)

lemma positive (hs : 0 ≤ s) : 0 < (matrix O D S.A ω s).det :=
  matrix_positive O D S.A ω hs (h.normalized hs _)

lemma gram (hs : 0 ≤ s) :
    (matrix O D S.A ω s)ᵀ * matrix O D S.A ω s = Transport.metric O D S.A ω s :=
  matrix_gram O D S.A ω (h.normalized hs _)

lemma twist (hs : 0 ≤ s) : (pairing (matrix O D S.A ω s) (affineVelocity O D S.A ω s)).im = 0 := by
  have hv := affine_parallel O D ω h.order hs (h.metric s hs _)
  exact pairing_symm (h.positive ω hs) (congrArg (fun M : M2 => M 0 1) hv)

lemma expansion (hs : 0 < s) :
    (pairing (matrix O D S.A ω s) (affineVelocity O D S.A ω s)).re =
      distance O D ω s * slope O D ω s := by
  have hd := Matrix2x2.hasDerivAt_det (E := matrix O D S.A ω) (E' := affineVelocity O D S.A ω)
    (matrix_derivative O D ω h.order s)
  have hh : HasDerivAt (fun t => (matrix O D S.A ω t).det)
      (2 * distance O D ω s * slope O D ω s) s := by
    refine ((distance_derivative O D ω s).pow 2).congr_deriv
      (by norm_num) |>.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with t ht
    exact h.determinant ω (le_of_lt ht)
  have he := hd.unique hh
  rw [frob_trace,Matrix.trace_fin_two,pairing_trace] at he
  linarith

lemma distance_acceleration (hs : 0 < s) :
    HasDerivAt (slope O D ω)
      (-(S.κ (position O D ω s) / factor O (sourceAt O ω)) * slope O D ω s ^ 2) s := by
  have ha := (D.rays (pt (sourceAt O ω))).acceleration hs
  have he : (D.rays (pt (sourceAt O ω))).κ (distance O D ω s) =
      S.κ (position O D ω s) / factor O (sourceAt O ω) :=
    h.calibrated _ (pt_dot_self _) _ ((D.rays _).radius_ge hs.le)
  exact ha.congr_deriv (by rw [← he]; rfl)

omit h in
lemma pairing_diagonal (M : M2) : pairing M M = (M.det : ℂ) := by
  apply Complex.ext
  · have ht := (frob_trace M M).trans (by rw [Matrix.trace_fin_two,pairing_trace])
    rw [frob_cof_self] at ht
    rw [Complex.ofReal_re]
    linarith
  · exact pairing_self M

lemma cancellation (hs : 0 < s) :
    slope O D ω s * slope O D ω s + distance O D ω s *
      (-(S.κ (position O D ω s) / factor O (sourceAt O ω)) * slope O D ω s ^ 2) =
      (affineVelocity O D S.A ω s).det -
        D.outgoing O T s (pt (sourceAt O ω)) * (matrix O D S.A ω s).det := by
  have hj : D.outgoing O T s (pt (sourceAt O ω)) =
      T.j (position O D ω s) * advance O D ω s ^ 2 := by
    rw [Gauge.outgoing,advance,inv_pow,div_eq_mul_inv]
    rfl
  have hk : S.κ (position O D ω s) = radius O D ω s / 2 *
      (quadratic (optical (S.A (position O D ω s)) (rate S.A (position O D ω s))) +
        2 * T.j (position O D ω s)) := h.radial _ hs _
  rw [hj,hk,h.determinant ω hs.le,velocity_det O D ω h.order (h.metric _ hs.le _),
    slope_eq,← rescale_radius]
  have hf := factor_positive O (sourceAt O ω)
  field_simp
  ring

theorem jacobi (hs : 0 < s) {W : M2} (hw : HasMatrixDerivAt (affineVelocity O D S.A ω) W s) :
    pairing (matrix O D S.A ω s) W =
      ((-(D.outgoing O T s (pt (sourceAt O ω)) * (matrix O D S.A ω s).det) : ℝ) : ℂ) := by
  have hp := pairing_deriv (M := matrix O D S.A ω) (N := affineVelocity O D S.A ω)
    (matrix_derivative O D ω h.order s) hw
  have hf := ((distance_derivative O D ω s).mul (h.distance_acceleration ω hs)).ofReal_comp
  have he := hp.unique (hf.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hs] with t ht
    apply Complex.ext
    · exact h.expansion ω ht
    · exact h.twist ω (le_of_lt ht)))
  rw [pairing_diagonal,h.cancellation ω hs,Complex.ofReal_sub,sub_eq_add_neg] at he
  rw [Complex.ofReal_neg]
  exact add_left_cancel he

theorem focusing_eq (hs : 0 < s) {W : M2}
    (hw : HasMatrixDerivAt (affineVelocity O D S.A ω) W s) :
    focusing (matrix O D S.A ω s) W = D.outgoing O T s (pt (sourceAt O ω)) := by
  have hd := h.positive ω hs.le
  have he := congrArg Complex.re (h.jacobi ω hs hw)
  rw [pairing_focus _ _ hd,Complex.ofReal_re,neg_inj] at he
  exact mul_right_cancel₀ hd.ne' he

/-- All generators are smooth. The distinguished element of the finite
break set merely fixes a first matching point. The optical identities
above also hold at this level. -/
def ray (h : Rays O D S T) (ω : RN.Angle) : D3Ray where
  T := 1
  hT := one_pos
  cuts := {1}
  finite := Set.finite_singleton _
  start := rfl
  first _ hs := (Set.mem_singleton_iff.mp hs).symm.le
  α s := plus (matrix O D S.A ω s)
  β s := minus (matrix O D S.A ω s)
  α₁ s := plus (affineVelocity O D S.A ω s)
  β₁ s := minus (affineVelocity O D S.A ω s)
  j s := D.outgoing O T s (pt (sourceAt O ω))
  u := delay O D (RN.sky ω)
  offset := interceptShear O ω S
  continuousOn_α := (cont_plus (matrix_continuous O D ω h.order)).continuousOn
  continuousOn_β := (cont_minus (matrix_continuous O D ω h.order)).continuousOn
  hα₁c := (cont_plus (velocity_continuous O D ω h.order)).continuousOn
  hα s _ _ := deriv_plus (matrix_derivative O D ω h.order s)
  hβ s _ _ := deriv_minus (matrix_derivative O D ω h.order s)
  hdet _ hs := by
    have hp := h.positive ω hs
    rw [Matrix2x2.det_eq] at hp
    exact sub_pos.mp hp
  hj0 _ hs := h.focus_nonnegative ω hs
  flux := (((cont_plus (matrix_continuous O D ω h.order)).star.mul
    (cont_plus (velocity_continuous O D ω h.order))).sub
    ((cont_minus (matrix_continuous O D ω h.order)).star.mul
      (cont_minus (velocity_continuous O D ω h.order)))).continuousOn
  second_off := by
    intro s hs _
    obtain ⟨W,hw⟩ := matrix_second O D ω h.order hs
    refine ⟨plus W,minus W,deriv_plus hw,deriv_minus hw,?_,h.twist ω hs.le⟩
    rw [← Matrix2x2.det_eq]
    exact h.jacobi ω hs hw
  α_lim := alpha_limit O D ω S h.order (h.endMetric _)
  β_lim := beta_limit O D ω S h.order
  α₁_lim := alpha_slope_limit O D ω S h.order
  β₁_lim := beta_slope_limit O D ω S h.order

lemma ray_matrix (s : ℝ) : (h.ray ω).M s = matrix O D S.A ω s :=
  ofPM_decompose _

lemma ray_velocity (s : ℝ) : (h.ray ω).Dm s = affineVelocity O D S.A ω s :=
  ofPM_decompose _

lemma ray_density (hs : 0 ≤ s) : (h.ray ω).ρ s = distance O D ω s ^ 2 :=
  (Matrix2x2.det_eq (matrix O D S.A ω s)).symm.trans (h.determinant ω hs)

lemma ray_radius (hs : 0 ≤ s) : (h.ray ω).r s = distance O D ω s := by
  rw [D3Ray.r,h.ray_density ω hs,sqrt_sq (distance_pos O D ω hs).le]

lemma ray_gram (hs : 0 ≤ s) :
    ((h.ray ω).M s)ᵀ * (h.ray ω).M s = Transport.metric O D S.A ω s := by
  rw [h.ray_matrix,h.gram ω hs]

lemma ray_represents (hs : 0 ≤ s) : Represents (axes ω) (RN.sky ω)
    ((residualData O h.chart h.order).C (delay O D) s (RN.sky ω)) ((h.ray ω).M s) := by
  rw [h.ray_matrix]
  exact represents O ω h.chart h.order hs

end Rays

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
