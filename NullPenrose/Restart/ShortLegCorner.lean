module

public import NullPenrose.Restart.LongLegSeed
public import NullPenrose.Restart.CompanionEquations

/-!
# The companion jet at the common sphere

Its two expansions match the prescribed opposite expansions. The
electric scalar changes sign when the generators are interchanged,
and the cross derivative of the potential gives the prescribed flux.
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

namespace Companion.Seed

variable (C : Seed) (ν : ℝ)

theorem short_expansion (h : p 0 = 0) (k : Index) :
    GaugeData.Leg.expansion 0 1 (C.metric ν p) (pdM (C.metric ν) p) k =
      pd k (C.screen ν).s p / C.area p := by
  have he := (C.screen ν).jet h
  have hv : C.metric ν p = ((C.screen ν).data p).jet.value := congrArg MetricJet.value he
  have hd : pdM (C.metric ν) p = ((C.screen ν).data p).jet.first := congrArg MetricJet.first he
  rw [hv,hd,((C.screen ν).data p).rate (C.nondegenerate ν h)]
  simp only [Screen.data,C.on_leg ν h]

theorem short_normal (h : p 0 = 0) :
    GaugeData.Leg.expansion 0 1 (C.metric ν p) (pdM (C.metric ν) p) 0 =
      C.normal ν p / C.area p := by rw [C.short_expansion ν h,C.normal_rate ν h]

theorem short_shift (h : p 0 = 0) (k : Index) :
    pdM (C.metric ν) p 0 1 k = ![0,0,C.x p,C.y p] k := by
  have he := (C.screen ν).jet h
  have hd : pdM (C.metric ν) p = ((C.screen ν).data p).jet.first := congrArg MetricJet.first he
  rw [hd]
  fin_cases k <;> rfl

theorem short_electric (h : p 0 = 0) :
    GaugeData.Leg.electric 0 1 (pdA C.potential p) = C.electric p := by
  rw [GaugeData.Leg.electric,C.electric_in,C.electric_out h]
  ring

theorem short_positive {O : Set ℝ} {W : Set Plane}
    (hp : p ∈ LegStrip 0 1 O W) : AngularPositive (C.metric ν p) := by
  rw [C.values ν hp.1]
  exact angularPositive_table (C.area_pos _)

end Companion.Seed

namespace LongLeg.Data

variable (D : Data)

def companionMetric (i : Bool) := (D.seed i).metric D.ν

def companionPotential (i : Bool) := (D.seed i).potential

theorem opposite (i : Bool) (hv : p 0 = 0) (hu : p 1 = 0) :
    D.Opposite (D.companionMetric i) (D.companionPotential i) i p := by
  let C := D.seed i
  have hs := (C.pos p).ne'
  have hx := C.initial_shift hu
  change D.Opposite (C.metric D.ν) C.potential i p
  constructor
  · rw [C.values D.ν hv,(C.start hu).1]
  · rw [C.potential_start hu]
    ext k
    fin_cases k <;> rfl
  · rw [C.short_expansion D.ν hv,C.tangent_rate D.ν (by decide) hv,
      C.corner_rate hu,(C.start hu).1]
    exact mul_div_cancel_left₀ _ hs
  · rw [C.short_normal D.ν hv,C.normal_start D.ν hu,(C.start hu).1]
    exact mul_div_cancel_left₀ _ hs
  · intro k _
    rw [C.short_shift D.ν hv,hx.1,hx.2]
    fin_cases k <;> rfl
  · rw [C.short_electric hv,C.electric_start hu]
  · exact C.electric_in p

theorem companion_compatible {W : Set Plane} (hw : IsOpen W) :
    Stereo.Compatible W D.metric D.companionMetric D.potential D.companionPotential :=
  D.compatible hw (fun i _ hv hu _ => D.opposite i hv hu)

theorem companion_positive {O : Set ℝ} {W : Set Plane} :
    ScreenPositive 0 1 O W D.companionMetric :=
  fun i _ hp => (D.seed i).short_positive D.ν hp

end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
