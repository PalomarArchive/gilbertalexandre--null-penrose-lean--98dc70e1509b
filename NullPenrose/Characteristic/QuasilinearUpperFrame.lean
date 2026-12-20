module

public import NullPenrose.Characteristic.QuasilinearUpperCorner
public import NullPenrose.Restart.CornerActualCongrFrame

/-!
# Invertibility and normalization of the upper coordinate frame
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.TransverseFamily Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open scoped Matrix.Norms.Operator

variable {g : Spacetime → Mat} {x : Plane} {L R : LegJet Spacetime}
  {z : Parameters} {s : Face} {U : Slice → Spacetime} {i : Bool}

open GaugeData.Leg NullPenrose.Curvature

namespace LegJet

structure Adapted (L : LegJet Spacetime) (g : Spacetime → Mat) (z : Parameters) : Prop where
  symm : (g (L.point z))ᵀ = g (L.point z)
  unit : IsUnit (g (L.point z))
  null : pair (g (L.point z)) (L.tangent z) (L.tangent z) = 0
  orthogonal : ∀ w, pair (g (L.point z)) (L.tangent z) (L.angular z w) = 0
  opposite : IsOpposite (g (L.point z)) (L.tangent z) (screenMap L.point z) (L.normal z)
  immersion : Function.Injective (screenMap L.point z)

namespace Adapted

variable (h : L.Adapted g z)
include h

theorem basis : IsUnit (Normal.frame (L.tangent z) (L.normal z) (screenMap L.point z)) := by
  have hd := Normal.dual_unit h.symm h.unit h.null h.orthogonal h.opposite h.immersion
  rw [Normal.dual,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,Matrix.det_transpose,
    isUnit_iff_ne_zero] at hd
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact left_ne_zero_of_mul hd

theorem spans_at (v : Spacetime) : ∃ a b : ℝ, ∃ w : Plane,
    v = a • L.tangent z + b • L.normal z + L.angular z w := by
  obtain ⟨y,hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h.basis v
  rw [Normal.frame_mul] at hy
  exact ⟨y 0,y 1,![y 2,y 3],hy.symm⟩

omit h in
theorem spans (h : L.Adapted g (0,x)) : L.Spans x := h.spans_at

theorem normalized : pair (g (L.point z)) (L.tangent z) (L.normal z) = -1 :=
  (Normal.pair_symm h.symm _ _).trans h.opposite.normalized

end Adapted

end LegJet

/-- Coordinate representatives with the prescribed position and normal
derivative on one of the two characteristic faces. -/
structure Represents (U : Slice → Spacetime) (s : Face)
    (L : LegJet Spacetime) (z : Parameters) : Prop where
  smooth : ContDiffAt ℝ ∞ U (s.includeLeg z)
  trace : U ∘ s.includeLeg =ᶠ[𝓝 z] L.point
  normal : fderiv ℝ U (s.includeLeg z) (axis s.n) = L.normal z

def change (U : Slice → Spacetime) : Spacetime → Spacetime := U ∘ fromChart

def matrix (U : Slice → Spacetime) (s : Face) (z : Parameters) : Mat :=
  jacMat (change U) (toChart (s.includeLeg z))

namespace Represents

variable (h : Represents U s L z)
include h

theorem eval : change U (toChart (s.includeLeg z)) = L.point z := by
  rw [change,Function.comp_apply,from_to]
  exact h.trace.eq_of_nhds

theorem regular : ContDiffAt ℝ ∞ (change U) (toChart (s.includeLeg z)) := by
  apply ContDiffAt.comp _ _ fromChart.contDiff.contDiffAt
  rw [from_to]
  exact h.smooth

theorem column (k : Slot) :
    matrix U s z *ᵥ Pi.single k 1 = fderiv ℝ U (s.includeLeg z) (axis k) := by
  have hd : DifferentiableAt ℝ U (fromChart (toChart (s.includeLeg z))) := by
    rw [from_to]
    exact h.smooth.differentiableAt (by simp)
  funext j
  rw [matrix,mulVec_single_one]
  change jacMat (change U) (toChart (s.includeLeg z)) j k = _
  rw [jacMat_apply_eq (h.regular.differentiableAt (by simp)),
    change,fderiv_comp _ hd fromChart.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv,from_to,chart_axis]

theorem transverse : matrix U s z *ᵥ Pi.single s.n 1 = L.normal z := by
  rw [h.column,h.normal]

theorem along (v : Parameters) :
    fderiv ℝ U (s.includeLeg z) (s.includeLeg v) = fderiv ℝ L.point z v := by
  rw [← h.trace.fderiv_eq,fderiv_comp _ (h.smooth.differentiableAt (by simp))
    s.includeLeg.differentiableAt,ContinuousLinearMap.fderiv]
  rfl

theorem generator : matrix U s z *ᵥ Pi.single s.t 1 = L.tangent z := by
  rw [h.column,← s.include_tangent,h.along]
  rfl

theorem angular (j : Fin 2) :
    matrix U s z *ᵥ Pi.single j.succ.succ 1 = L.angular z (planeAxis j) := by
  rw [h.column,← s.include_angular,h.along]
  rfl


theorem screen (w : Plane) : matrix U s z *ᵥ
    (w 0 • Pi.single (2:Slot) 1 + w 1 • Pi.single (3:Slot) 1) = L.angular z w := by
  have h₀ : planeAxis 0 = ![1,0] := by ext k; fin_cases k <;> simp [planeAxis]
  have h₁ : planeAxis 1 = ![0,1] := by ext k; fin_cases k <;> simp [planeAxis]
  have h₂ := h.angular 0
  have h₃ := h.angular 1
  change matrix U s z *ᵥ Pi.single (2:Slot) 1 = screenMap L.point z (planeAxis 0) at h₂
  change matrix U s z *ᵥ Pi.single (3:Slot) 1 = screenMap L.point z (planeAxis 1) at h₃
  rw [mulVec_add,mulVec_smul,mulVec_smul,h₂,h₃,h₀,h₁,← Normal.split]
  rfl

theorem unit (ha : L.Adapted g z) : IsUnit (matrix U s z) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨a,b,w,he⟩ := ha.spans_at v
  refine ⟨a • Pi.single s.t 1 + b • Pi.single s.n 1 +
    (w 0 • Pi.single (2:Slot) 1 + w 1 • Pi.single (3:Slot) 1),?_⟩
  rw [mulVec_add,h.screen,mulVec_add,mulVec_smul,mulVec_smul,h.generator,h.transverse,← he]

end Represents

theorem pull_entry (G J : Mat) (i j : Index) :
    Rechart.pull J G i j = pair G (J *ᵥ Pi.single i 1) (J *ᵥ Pi.single j 1) := by
  rw [Rechart.pull,Matrix.mul_assoc,RadialChart.pair,mulVec_single_one,mulVec_single_one]
  rfl

theorem Represents.block (h : Represents U s L z) (ha : L.Adapted g z) :
    NullBlock s.n s.t (Rechart.pull (matrix U s z) (g (L.point z))) := by
  have hu := h.unit ha
  refine ⟨s.distinct,((Matrix.isUnit_transpose _).mpr hu |>.mul ha.unit).mul hu,?_,?_,?_⟩
  · unfold Rechart.pull Matrix.IsSymm
    rw [transpose_mul,transpose_mul,transpose_transpose,ha.symm,Matrix.mul_assoc]
  · intro k
    rw [pull_entry,h.transverse]
    by_cases hk : k = s.t
    · rw [hk,h.generator,ha.opposite.normalized,ite_eq_left rfl]
    rw [ite_eq_right hk]
    by_cases hn : k = s.n
    · rw [hn,h.transverse,ha.opposite.null]
    obtain ⟨j,rfl⟩ := s.angular_index hn hk
    rw [h.angular]
    exact ha.opposite.orthogonal _
  intro k
  rw [pull_entry,h.generator]
  by_cases hn : k = s.n
  · rw [hn,h.transverse,ha.normalized,ite_eq_left rfl]
  rw [ite_eq_right hn]
  by_cases ht : k = s.t
  · rw [ht,h.generator,ha.null]
  obtain ⟨j,rfl⟩ := s.angular_index hn ht
  rw [h.angular,ha.orthogonal]

theorem represents_long (i : Bool) (h : ∀ᶠ y in 𝓝 z.2, Compatible L R y)
    (hl : L.Smooth z) : Represents (coordinate i L R) .u L z := by
  rcases z with ⟨v,y⟩
  have hh : Compatible L R y := h.self_of_nhds
  refine ⟨hh.long_smooth i hl,?_,hh.long_normal i hl⟩
  filter_upwards [continuous_snd.continuousAt.eventually h] with q hq
  exact hq.long i q.1

theorem represents_short (i : Bool) (h : ∀ᶠ y in 𝓝 z.2, Compatible L R y)
    (hr : R.Smooth z) : Represents (coordinate i L R) .v R z := by
  rcases z with ⟨u,y⟩
  have hh : Compatible L R y := h.self_of_nhds
  refine ⟨hh.short_smooth i hr,?_,hh.short_normal i hr⟩
  filter_upwards [continuous_snd.continuousAt.eventually h] with q hq
  exact hq.short i q.1

end NullPenrose.Characteristic.Goursat.Crossing.Upper
