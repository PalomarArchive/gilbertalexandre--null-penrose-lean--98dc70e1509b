module

public import NullPenrose.Restart.CornerGlobalOverlap
public import NullPenrose.Characteristic.QuasilinearStereoWeight

/-!
# Global tensor fields from the two compact stereographic cores
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

namespace Global

open NullPenrose.Curvature
open scoped Matrix.Norms.Operator

variable {k : Bool} {p : Spacetime} {x : Plane}
    {f g : Slice → Value} {w : Bool → Slice → Value}

theorem supported {y : Sphere} (hy : y ∈ tsupport (weight i)) : y ∈ away i :=
  (core_inside i (interior_subset (weight_support i hy))).1

theorem weight_zero (h : x ∉ overlap i j) : weight j (point i x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun hp => h (supported hp)

theorem weight_germ (h : q.2.2 ∉ overlap i j) :
    ∀ᶠ p : Slice in 𝓝 q, weight j (point i p.2.2) = 0 := by
  have hh : point i q.2.2 ∉ tsupport (weight j) := fun hp => h (supported hp)
  have hc := ((point_cont i).comp (continuous_snd.comp continuous_snd :
    Continuous (fun p : Slice => p.2.2))).continuousAt (x := q)
  exact hc.eventually (notMem_tsupport_iff_eventuallyEq.mp hh)

def term (w : Bool → Slice → Value) (i j : Bool) (q : Slice) :=
  weight j (point i q.2.2) • transfer (cover.change i j) (action i j) (w j) q

theorem term_smooth (hw : ∀ j, ContDiff ℝ ∞ (w j)) (i j : Bool) :
    ContDiff ℝ ∞ (term w i j) := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  by_cases hx : q.2.2 ∈ overlap i j
  · exact ((weight_smooth j i).comp (contDiff_snd.comp contDiff_snd)).contDiffAt.smul
      (transferred_smooth hx (hw j).contDiffAt)
  apply (show ContDiffAt ℝ ∞ (fun _ : Slice => (0 : Value)) q from
    contDiffAt_const).congr_of_eventuallyEq
  filter_upwards [weight_germ hx] with p hp
  simp only [term,hp,zero_smul]

theorem term_change (w : Bool → Slice → Value) (h : q.2.2 ∈ overlap i j) (k : Bool) :
    term w i k q = transfer (cover.change i j) (action i j) (term w j k) q := by
  rw [transfer,term,term,same h,map_smul]
  by_cases hk : q.2.2 ∈ overlap i k
  · exact congrArg (fun y => weight k (point i q.2.2) • y) (transfer_compose h hk (w k)).symm
  rw [weight_zero hk,zero_smul,zero_smul]

/-- A smooth extension even off the closed slab. Angular covariance
continues to hold there, where the auxiliary chart extensions can disagree. -/
def globalField (w : Bool → Slice → Value) (i : Bool) : Slice → Value :=
  term w i false + term w i true

theorem globalField_smooth (hw : ∀ j, ContDiff ℝ ∞ (w j)) (i : Bool) :
    ContDiff ℝ ∞ (globalField w i) :=
  (term_smooth hw i false).add (term_smooth hw i true)

theorem globalField_change (w : Bool → Slice → Value) (h : q.2.2 ∈ overlap i j) :
    globalField w i q = transfer (cover.change i j) (action i j) (globalField w j) q := by
  rw [globalField,globalField,Pi.add_apply,term_change w h false,term_change w h true]
  exact (map_add (action i j q) _ _).symm

theorem term_core (hc : cover.Consistent w action U V)
    (hu : q.1 ∈ Icc 0 U) (hv : q.2.1 ∈ Icc 0 V)
    (hi : point i q.2.2 ∈ core i) (j : Bool) :
    term w i j q = weight j (point i q.2.2) • w i q := by
  unfold term
  by_cases hj : point i q.2.2 ∈ tsupport (weight j)
  · have hh : q.2.2 ∈ cover.common i j :=
      ⟨point i q.2.2,⟨hi,interior_subset (weight_support j hj)⟩,angular_point i q.2.2⟩
    rw [hc i j (show q ∈ slab U V (cover.common i j) from ⟨hu,hv,hh⟩)]
  rw [image_eq_zero_of_notMem_tsupport hj,zero_smul,zero_smul]

theorem globalField_core (hc : cover.Consistent w action U V)
    (hu : q.1 ∈ Icc 0 U) (hv : q.2.1 ∈ Icc 0 V)
    (hi : point i q.2.2 ∈ core i) :
    globalField w i q = w i q := by
  rw [globalField,Pi.add_apply,term_core hc hu hv hi,term_core hc hu hv hi,
    ← add_smul,weight_sum,one_smul]

theorem globalField_from_core (hc : cover.Consistent w action U V)
    (hu : q.1 ∈ Icc 0 U) (hv : q.2.1 ∈ Icc 0 V)
    (hi : point i q.2.2 ∈ core j) :
    globalField w i q = transfer (cover.change i j) (action i j) (w j) q := by
  have hx : q.2.2 ∈ overlap i j := (core_inside j hi).1
  have hy : point j (cover.change i j q).2.2 ∈ core j := by rwa [same hx]
  rw [globalField_change w hx,transfer,transfer,globalField_core (q := cover.change i j q) hc hu hv hy]

def region (i j : Bool) := point i ⁻¹' interior (core j)

theorem region_open (i j : Bool) : IsOpen (region i j) :=
  isOpen_interior.preimage (point_cont i)

theorem region_subset : region i j ⊆ overlap i j :=
  fun _ hx => (core_inside _ (interior_subset hx)).1

theorem change_common (hx : point i q.2.2 ∈ core j) :
    (cover.change i j q).2.2 ∈ cover.common j j :=
  ⟨point i q.2.2,⟨hx,hx⟩,rfl⟩

/-- The angular extension agrees to all orders with the chosen chart
also on the endpoints of each characteristic leg. -/
theorem globalField_jets (hc : cover.Consistent w action U V)
    (hw : ∀ j, ContDiff ℝ ∞ (w j)) (hU : 0 < U) (hV : 0 < V)
    (hu : q.1 ∈ Icc 0 U) (hv : q.2.1 ∈ Icc 0 V)
    (hx : point i q.2.2 ∈ interior (core j)) (n : ℕ) :
    iteratedFDeriv ℝ n (globalField w i) q =
      iteratedFDeriv ℝ n (transfer (cover.change i j) (action i j) (w j)) q := by
  have hd : UniqueDiffOn ℝ (slab U V (region i j)) :=
    (uniqueDiffOn_Icc hU).prod ((uniqueDiffOn_Icc hV).prod (region_open i j).uniqueDiffOn)
  have hq : q ∈ slab U V (region i j) := ⟨hu,hv,hx⟩
  have he : EqOn (globalField w i) (transfer (cover.change i j) (action i j) (w j))
      (slab U V (region i j)) := fun _ hp =>
    globalField_from_core hc hp.1 hp.2.1 (interior_subset hp.2.2)
  have hh := transferred_smooth (region_subset hq.2.2) (hw j).contDiffAt
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hd
    ((globalField_smooth hw i).contDiffAt.of_le (by simp)) hq,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hd (hh.of_le (by simp)) hq,
    iteratedFDerivWithin_congr he hq]

end Global

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
