module

public import NullPenrose.Restart.ShortLegReadings
public import NullPenrose.Restart.CornerActualLegWindow

/-!
# Reversing the radial characteristic cylinder

A constant boost leaves each angular cut fixed. The vanishing torsion
of the constructed slab supplies the corner connection and the graph
normal is exactly the negative of the original transverse coordinate
vector.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg
open NullPenrose.Characteristic.Goursat.Chart
open Stereo

variable {i j : Bool} {p : Coord}

open NullPenrose.Characteristic.Goursat
open Einstein
open Transverse (slab)
open Stereo.Global
open Crossing.Upper
open scoped Matrix.Norms.Operator

namespace LongLeg.Data

variable (D : Data)

/-- A smooth outgoing solution with vanishing angular connection on
every constant-radius cut, including on the auxiliary upper cut. -/
structure Outgoing (W H : ℝ) (w : Bool → Slice → Value) : Prop where
  slab : Graph.OldSlab D.ν W H w
  connection : ∀ i, ∀ q : Slice, q.1 = 0 → q.2.1 ∈ Icc 0 H → TorsionFree (w i) q
  data : ∀ i, ∀ z ∈ LegStrip 1 0 (Icc 0 H) (Stereo.cover.common i i),
    D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) z

theorem outgoing_exists {H : ℝ} (hH : 0 < H) :
    ∃ W w, D.Outgoing W H w := by
  obtain ⟨W,hW,w,hc,hs,hp,hr,hg⟩ := D.global_realization hH
  have h (i : Bool) (p : Coord) (hv : p 0 ∈ Ioo 0 H) (hu : p 1 = 0) :
      Horizon (w i) (fromChart p) := (hr i _ hu (Ioo_subset_Icc_self hv)).1
  refine ⟨W,w,⟨hW,hH,hs,hc,hp,?_,?_,?_⟩,fun i q hu ht => (hr i q hu ht).2,hg⟩
  · intro i p hv hu
    simpa only [to_from] using (h i p hv hu).block
  · intro i p hv hu
    simpa only [to_from] using (h i p hv hu).affine
  intro i p hv hu
  simpa only [to_from] using (h i p hv hu).potential

theorem constant_factor : Graph.Factor (fun _ => 1) :=
  ⟨fun _ => zero_lt_one,fun _ => contDiff_const⟩

def reverseInterval (a H : ℝ) := Ioo (a - H) a

theorem fits (a H : ℝ) :
    Graph.Fits a H (reverseInterval a H) (fun _ => 1) (fun _ => 1) := by
  intro t ht y
  change a - H < t ∧ t < a at ht
  rw [mul_one,div_one]
  constructor <;> linarith [ht.1,ht.2]

abbrev reversed (w : Bool → Slice → Value) (a : ℝ) :=
  Graph.reversed w a (fun _ => 1) (fun _ => 1)

variable {w : Bool → Slice → Value} {a W H : ℝ}

theorem reversed_point (w : Bool → Slice → Value) (a : ℝ) (i : Bool)
    (z : Leg.Parameters) : (reversed w a i).point z = toChart (0,a - z.1,z.2) := by
  simp [reversed,Graph.reversed,Graph.leg,Graph.point,Graph.reversed_parameter,
    Graph.localFactor]

theorem factor_one (i : Bool) :
    Graph.localFactor (fun _ => 1) i = fun _ => 1 := rfl

theorem reversed_normal (w : Bool → Slice → Value) (a : ℝ) (i : Bool)
    (z : Leg.Parameters) : (reversed w a i).normal z = -(Pi.single 1 1 : Coord) := by
  have hs : Graph.slope (Graph.oldCut a (Graph.localFactor (fun _ => 1) i))
      (Graph.ratio (Graph.localFactor (fun _ => 1) i) (Graph.localFactor (fun _ => 1) i)) z = 0 := by
    rw [factor_one,show Graph.oldCut a (fun _ => 1) = fun _ => a by
      funext k;exact div_one _,show Graph.ratio (fun _ => 1) (fun _ => 1) = fun _ => 1 by
      funext k;exact div_one _]
    ext v
    rw [Graph.slope_eq contDiffAt_const contDiffAt_const]
    simp
  have h₀ : (![0,0,0,0] : Coord) = 0 := by funext i;fin_cases i <;> rfl
  simp only [reversed,Graph.reversed,Graph.leg,hs,Graph.normal,Graph.unscaled,
    Graph.sharp,zero_apply,h₀,mulVec_zero]
  simp [Graph.ratio,Graph.localFactor,RadialChart.pair,Graph.e]

namespace Outgoing

variable {D : Data} (h : D.Outgoing W H w)
include h

theorem readings (ha : a ∈ Ioo 0 H) :
    Graph.Readings w a (fun _ => 1) (fun _ => 1) := by
  intro i x
  let H₀ := pdM (Einstein.metric (w i)) (toChart (0,a,x))
  refine ⟨Matrix.of (fun j k => H₀ 0 j k / 2),fun _ => 0,?_⟩
  change Graph.Reading _ (pdM _ ((reversed w a i).point (0,x))) _ _ _ _ _ _
  rw [reversed_point,sub_zero,factor_one]
  have ht := h.connection i (0,a,x) rfl (Ioo_subset_Icc_self ha)
  constructor
  · intro k _ l _
    simp [H₀]
  · intro v
    have hz : Graph.connectionForm H₀ v = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [show H₀ 1 0 k = 0 from ht k hk,zero_div,mul_zero]
    rw [hz]
    have h₀ : (![0,0,0,0] : Coord) = 0 := by funext k;fin_cases k <;> rfl
    simp [Graph.physicalShape,Graph.sharp,h₀]
  intro v
  simp

theorem window (ha : a ∈ Ioo 0 H) :
    Crossing.Upper.Window D.ν W H (reverseInterval a H) w (reversed w a) :=
  h.slab.window constant_factor constant_factor isOpen_Ioo
    ⟨sub_neg.mpr ha.2,ha.1⟩ (fits a H) (h.readings ha)

end Outgoing
end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
