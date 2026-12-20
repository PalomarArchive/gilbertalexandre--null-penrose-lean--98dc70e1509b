module

public import NullPenrose.Restart.CornerActualLegSlab
public import NullPenrose.Restart.CornerActualLegCovariance

/-!
# The upper window requires optical readings only from the prescribed long leg
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open Chart.Einstein Chart.Stereo Chart.Stereo.Global

variable {ν U V : ℝ} {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily}
    {A T : PotentialFamily} {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {S : Stereo.Sources} {r w : Bool → Slice → Value}

variable {l u : Stereo.Sphere → ℝ} {I : Set ℝ} {a : ℝ}

def PrescribedReadings (G : MetricFamily) (a : ℝ) (l u : Stereo.Sphere → ℝ) : Prop :=
  ∀ i, ∀ x ∈ cover.common i i, ∃ B ρ,
    Reading (G i (toChart (0,oldCut a (localFactor l i) x,x)))
      (pdM (G i) (toChart (0,oldCut a (localFactor l i) x,x)))
      a (localFactor l i) (localFactor u i) x B ρ

theorem window (h : Realized L R ν U V S r w) (hU : 0 < U) (hV : 0 < V)
    (ho : Icc 0 V ⊆ O) (hp : ScreenPositive 1 0 O D G) (he : DataEquations 1 0 ν O D G A)
    (hl : Factor l) (hu : Factor u) (hi : IsOpen I) (h0 : 0 ∈ I)
    (hf : Fits a V I l u) (hr : PrescribedReadings G a l u) :
    Window ν U V I (globalField w) (reversed (globalField w) a l u) := by
  have hs := old_slab h hU hV ho hp he
  apply hs.of_torsion hl hu hi h0 hf
  apply torsion_of_cores hs.coherent (fun i x => hs.directed hl hu hf i (z := (0,x)) h0)
  intro i x hx y
  obtain ⟨_,_,hR⟩ := hr i x hx
  have hv : oldCut a (localFactor l i) x ∈ Icc 0 V := by
    have ht := hf 0 h0 (Stereo.point i x)
    rw [zero_mul,sub_zero] at ht
    exact Ioo_subset_Icc_self ht
  exact hs.torsion_zero hl hu h0 hf i x (core_reading h hU hV hx hv hR) y


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
