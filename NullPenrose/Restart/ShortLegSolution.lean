module

public import NullPenrose.Restart.ShortLegInitial
public import NullPenrose.Restart.LongLegTransverse
public import NullPenrose.Restart.CompanionNormalOverlap

/-!
# Realization on the first side of the characteristic cylinder

The angular laws of the explicitly integrated companion are precisely
the overlap and corner conditions needed for the Einstein–Maxwell
construction. In particular the incoming derivatives on the initial
section agree with the transverse data required by (E1).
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

namespace LongLeg.Data

variable (D : Data)

theorem companion_patch : LegPatch 0 1 univ univ D.companionMetric D.companionPotential :=
  ⟨Or.inr ⟨rfl,rfl⟩,isOpen_univ,isOpen_univ,fun _ => subset_univ _,
    fun i => ((D.seed i).screen D.ν).smooth,fun i => ((D.seed i).screen D.ν).symm,
    fun i => (D.seed i).smooth_potential,fun i _ hp => (D.seed i).nullBlock D.ν hp.1,
    fun i p _ => (D.seed i).affine D.ν p⟩

namespace Developed

variable {D : Data} {d V : ℝ} {S : Sources} {f w : Bool → Slice → Value}
  (h : D.Developed d V S f w)

include h

theorem pair : Stereo.Realized (D.patch isOpen_univ (fun _ => subset_univ _))
    D.companion_patch D.ν d V S f w := by
  refine ⟨h.physical,?_⟩
  intro i q hq s hs
  cases s
  · exact h.outgoing i q hq hs
  exact h.incoming i q hq hs

theorem start (hd : 0 ≤ d) (hV : 0 ≤ V)
    (hp : p ∈ LegStrip 1 0 (Icc 0 V) (Stereo.cover.common i i)) (hv : p 0 = 0) :
    D.Transverse i (Einstein.metric (w i)) (Einstein.potential (w i)) p := by
  obtain ⟨hm,ha⟩ := h.corner_jet hd hV hp.1 hv hp.2.2
  constructor
  · intro k _ l _
    rw [hm]
  intro k hk
  rw [ha,D.derivative i hp.1,ite_eq_left rfl]
  obtain ⟨hk₁,hk₀⟩ := mem_screen.mp hk
  fin_cases k
  · contradiction
  · contradiction
  · rfl
  · rfl

end Developed

theorem companion_traces (O : Set ℝ) :
    Traces 0 1 O D.companionMetric D.companionPotential :=
  Companion.short_traces (C := D.seed) (ν := D.ν) O D.seed_matched.charge
    D.seed_matched.electric D.seed_matched.potential D.seed_matched.shift
    D.seed_matched.area (D.seed_matched.normal D.ν)

/-- One-sided physical development for the free smooth radial data. -/
theorem realize {V : ℝ} (hV : 0 < V) :
    ∃ d > 0, ∃ S f w, D.Developed d V S f w :=
  D.realize_of_traces hV D.companion_traces

end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
