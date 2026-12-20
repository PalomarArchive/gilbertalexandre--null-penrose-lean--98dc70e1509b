module

public import NullPenrose.Restart.ReissnerNordstrom

/-!
# A smooth convex cutoff for a thin focusing layer

The normalized primitive of the smooth transition vanishes to all orders at
the terminal endpoint. Its divided difference provides a regular coframe
profile on both sides of the terminal graph.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Layer

def primitive (x : ℝ) := ∫ t in (0:ℝ)..x, Real.smoothTransition t

theorem derivative (x : ℝ) : HasDerivAt primitive (Real.smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
    Real.smoothTransition.continuous.continuousAt

theorem smooth_primitive : ContDiff ℝ ∞ primitive := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (derivative x).differentiableAt,?_⟩
  rw [show deriv primitive = Real.smoothTransition from funext fun x => (derivative x).deriv]
  exact Real.smoothTransition.contDiff

theorem convex_primitive (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem primitive_pos : 0 < primitive 1 :=
  intervalIntegral.integral_pos zero_lt_one Real.smoothTransition.continuous.continuousOn
    (fun _ _ => Real.smoothTransition.nonneg _)
    ⟨1,⟨zero_le_one,le_rfl⟩,Real.smoothTransition.pos_of_pos one_pos⟩

theorem primitive_zero {x : ℝ} (h : x ≤ 0) : primitive x = 0 := by
  rw [primitive,intervalIntegral.integral_symm]
  have he : (∫ t in x..0, Real.smoothTransition t) = ∫ _ in x..0, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    exact fun _ ht => Real.smoothTransition.zero_of_nonpos ht.2
  simp [he]

theorem primitive_nonneg (x : ℝ) : 0 ≤ primitive x := by
  rcases le_total x 0 with h | h
  · exact (primitive_zero h).ge
  exact intervalIntegral.integral_nonneg h fun _ _ => Real.smoothTransition.nonneg _

theorem primitive_le {x : ℝ} (h : x ≤ 1) : primitive x ≤ primitive 1 := by
  rcases le_total x 0 with ht | ht
  · exact (primitive_zero ht).trans_le primitive_pos.le
  exact intervalIntegral.integral_mono_interval le_rfl ht h
    (Eventually.of_forall fun _ => Real.smoothTransition.nonneg _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)


def cutoff : ConvexCutoff where
  χ x := primitive (1-x) / primitive 1
  χ' x := -Real.smoothTransition (1-x) / primitive 1
  χ'' x := deriv Real.smoothTransition (1-x) / primitive 1
  hχ x := by
    simpa [Function.comp_def] using ((derivative (1-x)).comp x
      ((hasDerivAt_id' x).const_sub 1)).div_const (primitive 1)
  hχ' x := by
    have hd : DifferentiableAt ℝ Real.smoothTransition (1-x) :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _
    simpa [Function.comp_def] using
      ((hd.hasDerivAt.comp x ((hasDerivAt_id' x).const_sub 1)).neg.div_const (primitive 1))
  zero := by rw [sub_zero,div_self primitive_pos.ne']
  nonneg _ _ := div_nonneg (primitive_nonneg _) primitive_pos.le
  le_one x hx := (div_le_one primitive_pos).mpr (primitive_le (sub_le_self _ hx))
  vanish _ hx := by rw [primitive_zero (sub_nonpos.mpr hx),zero_div]
  anti _ := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.smoothTransition.nonneg _))
    primitive_pos.le
  convex _ := div_nonneg (convex_primitive _) primitive_pos.le

theorem smooth_χ : ContDiff ℝ ∞ cutoff.χ :=
  (smooth_primitive.comp (contDiff_const.sub contDiff_id)).div_const _

theorem smooth_χ' : ContDiff ℝ ∞ cutoff.χ' :=
  ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).neg).div_const _

theorem smooth_χ'' : ContDiff ℝ ∞ cutoff.χ'' :=
  ((contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2.comp
    (contDiff_const.sub contDiff_id)).div_const _

theorem χ'_zero {x : ℝ} (hx : 1 ≤ x) : cutoff.χ' x = 0 := by
  simp [cutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

theorem χ''_zero {x : ℝ} (hx : 1 ≤ x) : cutoff.χ'' x = 0 := by
  have hm : IsLocalMin Real.smoothTransition (1-x) := by
    filter_upwards with y
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]
    exact Real.smoothTransition.nonneg _
  simp [cutoff,hm.deriv_eq_zero]


def ratio (x : ℝ) := (∫ t in (0:ℝ)..1, Real.smoothTransition ((1-x) * t)) / primitive 1

theorem ratio_eq (x : ℝ) : (1-x) * ratio x = cutoff.χ x := by
  rw [ratio,← mul_div_assoc]
  change (1-x) • (∫ t in (0:ℝ)..1, Real.smoothTransition ((1-x)*t)) / _ = _
  rw [intervalIntegral.smul_integral_comp_mul_left, mul_zero,mul_one]
  rfl

theorem ratio_zero : ratio 1 = 0 := by
  simp [ratio,Real.smoothTransition.zero_of_nonpos le_rfl]

theorem ratio_smooth : ContDiff ℝ ∞ ratio := by
  have hf : ContDiff ℝ ∞ (uncurry fun x t : ℝ => Real.smoothTransition ((1-x) * t)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_fst).mul contDiff_snd)
  exact (segment_smooth hf).div_const _

structure Parameters where
  a : ℝ
  b : ℝ
  δ : ℝ
  ha : 0 < a
  hab : a ≤ b
  hδ : 0 < δ

namespace Parameters

variable (L : Parameters)

def radius := cutoff.rδ L.a L.b L.δ

def speed := cutoff.rδ' L.a L.b L.δ

def acceleration := cutoff.rδ'' L.a L.b L.δ

def correction (s : ℝ) := -(L.b-L.a) / L.δ * ratio (s/L.δ)

theorem radius_eq (s : ℝ) :
    s + L.b + (L.δ-s) * L.correction s = L.radius s := by
  rw [correction,radius,ConvexCutoff.rδ,← ratio_eq]
  have := L.hδ
  field_simp
  ring

theorem correction_smooth : ContDiff ℝ ∞ L.correction :=
  contDiff_const.mul (ratio_smooth.comp (contDiff_id.div_const _))

theorem correction_zero : L.correction L.δ = 0 := by
  rw [correction,div_self L.hδ.ne',ratio_zero,mul_zero]

theorem radius_zero : L.radius 0 = L.a := cutoff.rδ_zero

theorem radius_outer {s : ℝ} (hs : L.δ ≤ s) : L.radius s = s + L.b :=
  cutoff.rδ_outer L.hδ hs

theorem radius_pos {s : ℝ} (hs : 0 ≤ s) : 0 < L.radius s :=
  (add_pos_of_nonneg_of_pos hs L.ha).trans_le (cutoff.rδ_bounds L.hδ L.hab hs).1

theorem radius_smooth : ContDiff ℝ ∞ L.radius :=
  (contDiff_id.add contDiff_const).sub
    (contDiff_const.mul (smooth_χ.comp (contDiff_id.div_const _)))

theorem speed_smooth : ContDiff ℝ ∞ L.speed :=
  contDiff_const.sub ((contDiff_const.mul (smooth_χ'.comp (contDiff_id.div_const _))).div_const _)

theorem acceleration_smooth : ContDiff ℝ ∞ L.acceleration :=
  ((contDiff_const.mul (smooth_χ''.comp (contDiff_id.div_const _))).div_const _).neg

theorem speed_outer {s : ℝ} (hs : L.δ ≤ s) : L.speed s = 1 := by
  simp [speed,ConvexCutoff.rδ',χ'_zero ((one_le_div L.hδ).mpr hs)]

theorem acceleration_outer {s : ℝ} (hs : L.δ ≤ s) : L.acceleration s = 0 := by
  simp [acceleration,ConvexCutoff.rδ'',χ''_zero ((one_le_div L.hδ).mpr hs)]


/-- A positive smooth ambient extension of the radius. -/
def positive (s : ℝ) := L.a * Fid (L.radius s / L.a)

theorem positive_smooth : ContDiff ℝ ∞ L.positive :=
  contDiff_const.mul (smooth_Fid.comp (L.radius_smooth.div_const _))

theorem positive_pos (s : ℝ) : 0 < L.positive s := mul_pos L.ha (Fid_pos _)

theorem positive_eq {s : ℝ} (hs : 0 ≤ s) : L.positive s = L.radius s := by
  have ht : L.a ≤ L.radius s :=
    (le_add_of_nonneg_left hs).trans (cutoff.rδ_bounds L.hδ L.hab hs).1
  rw [positive,Fid_eq ((by norm_num : (1:ℝ) / 2 ≤ 1).trans ((one_le_div L.ha).mpr ht)),
    mul_div_cancel₀ _ L.ha.ne']

def density (s : ℝ) := -L.acceleration s / L.positive s

theorem density_smooth : ContDiff ℝ ∞ L.density :=
  L.acceleration_smooth.neg.div L.positive_smooth fun _ => (L.positive_pos _).ne'

theorem density_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ L.density s := by
  rw [density,L.positive_eq hs]
  exact cutoff.jN_nonneg L.hδ L.hab L.ha hs

theorem density_outer {s : ℝ} (hs : L.δ ≤ s) : L.density s = 0 := by
  rw [density,L.acceleration_outer hs,neg_zero,zero_div]

end Parameters

end Layer

end RN


end

end NullPenrose.ShearedFit
