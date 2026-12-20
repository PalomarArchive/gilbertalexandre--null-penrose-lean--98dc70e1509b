module

public import NullPenrose.Uniformization.BondiGeneratorJets

/-!
# The metric and its connection on complete affine cuts

The angular metric is pulled into the observer's labels by the
orthogonal boost lift and the radius dilation. We calculate its
Christoffel correction and its mixed Codazzi contraction from the
parallel coframe, retaining the full angular dependence.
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

open ShearedFit.Angular

variable (O : Observer) (D : Gauge) (S : Expansion)

def intrinsic (z : Base3) :=
  let x := O.x z.2
  let w := backwards O z
  let r := D.rawRadius O w
  let g := angular x (S.A (r,x))
  D.fullRadius w ^ 2 • (O.U x).comp (g.comp (dual (O.U x)))

def intrinsicRate := ShearedFit.radial (intrinsic O D S)

def shape (ω : RN.Angle) (s : ℝ) :=
  metricShape (skyBlock (intrinsic O D S) ω s) (skyBlock (intrinsicRate O D S) ω s)

def divergenceShape (ω : RN.Angle) (s : ℝ) :=
  let g := skyBlock (intrinsic O D S) ω s
  let v := skyBlock (intrinsicRate O D S) ω s
  let dg := angularJet (intrinsic O D S) ω s
  let dv := angularJet (intrinsicRate O D S) ω s
  codazzi (metricShape g v) (shapeJet g v dg dv) (leviCivita g dg)

lemma intrinsic_eq {s : ℝ} (hs : 0 ≤ s) (y : V3) :
    intrinsic O D S (s,y) =
      O.f (O.x y) ^ 2 • (O.U (O.x y)).comp
        ((D.screen O S s (O.x y)).comp (dual (O.U (O.x y)))) := by
  simp only [intrinsic,D.raw_eq O (show 0 ≤ ((s,O.x y) : Base3).1 from hs),
    D.full_eq (show 0 ≤ ((s,O.x y) : Base3).1 from hs),backwards,Gauge.screen,follows,
    Gauge.tilted,level,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
    smul_smul,div_pow,mul_div_cancel₀ _ (sq_pos_of_pos (O.fpos _)).ne']

lemma intrinsic_block (ω : RN.Angle) {s : ℝ} (hs : 0 ≤ s) :
    skyBlock (intrinsic O D S) ω s = metric O D S.A ω s := by
  change block (axes ω) (D.fullRadius (backwards O (s,RN.sky ω)) ^ 2 •
    (O.U (pt (sourceAt O ω))).comp ((angular (pt (sourceAt O ω))
      (S.A (D.rawRadius O (backwards O (s,RN.sky ω)),pt (sourceAt O ω)))).comp
        (dual (O.U (pt (sourceAt O ω)))))) = _
  have ht : 0 ≤ (backwards O (s,RN.sky ω)).1 := hs
  rw [D.raw_eq O ht,D.full_eq ht,block_smul,block_lift]
  rfl

namespace Rays

variable {O D S} {T : Radiation} (h : Rays O D S T) (ω : RN.Angle) {s : ℝ}
include h

lemma intrinsic_smooth : ContDiff ℝ 2 (intrinsic O D S) := by
  have hi : ContDiff ℝ 2 (fun z : Base3 => O.x z.2) := O.x_C2.comp contDiff_snd
  have hu := O.U_C2.comp hi
  have hr := ((D.raw_smooth O h.chart).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4)).comp
    (backwards_smooth O)
  have ha := (h.order.order.smooth.of_le (by norm_num : (2:WithTop ℕ∞) ≤ (5:ℕ))).comp
    (hr.prodMk hi)
  have hg := ((projection (k := 2)).comp hi).add ha
  have hd := ((D.full_smooth h.chart).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4)).comp
    (backwards_smooth O)
  exact (hd.pow 2).smul (hu.clm_comp (hg.clm_comp (smooth_dual hu)))

lemma metric_gram (hs : 0 ≤ s) :
    skyBlock (intrinsic O D S) ω s =
      (skyBlock h.E ω s)ᵀ * skyBlock h.E ω s :=
  (intrinsic_block O D S ω hs).trans (h.gram_at ω hs).symm

lemma metric_rate (hs : 0 < s) :
    skyBlock (intrinsicRate O D S) ω s = metricRate (skyBlock h.E ω s) (skyBlock h.V ω s) := by
  have hd := skyBlock_deriv h.E_C1 ω s
  ext i j
  apply (skyBlock_deriv (h.intrinsic_smooth.of_le (by norm_num)) ω s i j).unique
  apply (hd.transpose.mul hd i j).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht
  exact congrArg (fun M : M2 => M i j) (h.metric_gram ω (le_of_lt ht))

lemma metric_jet (hs : 0 ≤ s) :
    angularJet (intrinsic O D S) ω s =
      fun i => metricRate (skyBlock h.E ω s) (h.d ω s i) := by
  have hm := h.intrinsic_smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have he := congr_cap (T := fun _ => s+1) (ω := ω) hm
    (product_smooth (transpose_smooth h.E_C1) h.E_C1) continuous_const
    (s := s) (fun p _ => by
      rw [product_block,transpose_block,h.metric_gram p hs]) (lt_add_one s)
  rw [he]
  funext i
  rw [product_jet (transpose_smooth h.E_C1) h.E_C1,transpose_jet h.E_C1,transpose_block]
  rfl

lemma metric_rate_jet (hs : 0 < s) :
    angularJet (intrinsicRate O D S) ω s =
      Parallel.velocityJet (skyBlock h.E ω s) (skyBlock h.V ω s) (h.d ω s) (h.dv ω s) := by
  have hg := radial_C1 h.intrinsic_smooth
  have hc := product_smooth (transpose_smooth h.E_C1) h.V_smooth
  have hd : ContDiff ℝ 1 (fun z => (2:ℝ) • product (transpose h.E) h.V z) :=
    (contDiff_const (c := (2:ℝ))).smul hc
  have he := congr_cap (T := fun _ => s+1) (ω := ω) hg hd continuous_const (s := s)
    (fun p _ => by
      change skyBlock (intrinsicRate O D S) p s = _
      rw [h.metric_rate p hs,metricRate,Parallel.gram_velocity
        (h.positive_at p hs.le).ne' (h.parallel_at p hs),← two_smul ℝ]
      change _ = block (axes p) ((2:ℝ) • product (transpose h.E) h.V (s,nVec p.1 p.2))
      rw [block_smul]
      exact congrArg ((2:ℝ) • ·) ((product_block _ _ p s).trans
        (congrArg (· * skyBlock h.V p s) (transpose_block _ _ _))).symm) (lt_add_one s)
  change angularJet (ShearedFit.radial (intrinsic O D S)) ω s = _
  rw [he]
  funext i
  rw [jet_smul hc,product_jet (transpose_smooth h.E_C1) h.V_smooth,
    transpose_jet h.E_C1,transpose_block]
  rfl

lemma mixed_shape (hs : 0 < s) :
    shape O D S ω s = inverse (skyBlock h.E ω s) * skyBlock h.V ω s := by
  rw [shape,h.metric_gram ω hs.le,h.metric_rate ω hs]
  exact Parallel.mixed_shape (h.positive_at ω hs.le).ne' (h.parallel_at ω hs)

lemma shape_trace (hs : 0 < s) : (shape O D S ω s).trace = ((h.ray ω).A s).trace := by
  rw [h.mixed_shape ω hs,h.A_eq ω hs,Matrix.trace_mul_comm]

def opticalJet (s : ℝ) :=
  Parallel.opticalJet (skyBlock h.E ω s) (skyBlock h.V ω s) (h.d ω s) (h.dv ω s)

theorem codazzi_eq (hs : 0 < s) :
    divergenceShape O D S ω s = NullConstraints.betaC ((h.ray ω).M s)
      (h.d ω s 0) (h.d ω s 1) ((h.ray ω).A s) (h.opticalJet ω s 0) (h.opticalJet ω s 1) := by
  have hm := (h.positive_at ω hs.le).ne'
  have hp := h.parallel_at ω hs
  rw [divergenceShape,h.metric_gram ω hs.le,h.metric_rate ω hs,h.metric_jet ω hs.le,
    h.metric_rate_jet ω hs,Parallel.mixed_shape_derivative hm _ _ hp,
    Parallel.connection_eq hm,Parallel.mixed_shape hm hp,h.A_eq ω hs,← h.E_block ω hs.le]
  exact Parallel.codazzi_eq hm hp _ _

lemma mixed_jet (hs : 0 < s) :
    Momentum.mixed ((h.ray ω).M s) ((h.ray ω).A s) (h.d ω s) (h.opticalJet ω s) =
      h.dv ω s := by
  have hm := (h.positive_at ω hs.le).ne'
  rw [h.A_eq ω hs,← h.E_block ω hs.le]
  funext i
  rw [Momentum.mixed,opticalJet,Parallel.opticalJet,Matrix.mul_assoc,
    inverse_left _ hm,Matrix.mul_one,sub_add_cancel]

end Rays

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
