module

public import NullPenrose.Restart.LongLegCommon
public import NullPenrose.Restart.LongLegTransverse

/-!
# The full first transverse geometric jet of the radial development
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace LongLeg

open Einstein

namespace Data

variable (D : Data) {W : Set Plane} {V : ℝ}
  (L : LegPatch 1 0 D.interval W D.metric D.potential)

variable {O : Set ℝ} {G : MetricFamily} {A : PotentialFamily}
    {S : Stereo.Sources} {f w : Bool → Slice → Value} {d : ℝ}

theorem transport (R : LegPatch 0 1 O W G A)
    (H : Stereo.Realized L R D.ν d V S f w) (hd : 0 < d) (hv : 0 < V) (i : Bool)
    (hstart : ∀ z ∈ LegStrip 1 0 (Icc 0 V) (cover.common i i), z 0 = 0 →
      D.Transverse i (Einstein.metric (w i)) (Einstein.potential (w i)) z) :
    ∀ z ∈ LegStrip 1 0 (Icc 0 V) (cover.common i i),
      D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) z := by
  have h := D.realized_from_pair L R H hd hv i
  refine fun z hz => h.geometry (fun _ hp => hp.2.1.1) ?_ hstart hz
  intro q hq t ht
  refine ⟨by simp [hq.1],by rw [update_self]; exact ⟨ht.1,ht.2.trans hq.2.1.2⟩,?_⟩
  have he : (fromChart (update q 0 t)).2.2 = (fromChart q).2.2 := by
    funext k
    fin_cases k <;> simp [fromChart]
  rw [he]
  exact hq.2.2

/-- At the initial section the transverse derivatives in the outgoing
problem are tangential to the companion leg. -/
theorem transverse_from_pair (R : LegPatch 0 1 O W G A)
    (H : Stereo.Realized L R D.ν d V S f w) (hd : 0 < d) (i : Bool)
    {p : Coord} (hp : p ∈ LegStrip 1 0 (Icc 0 V) (cover.common i i)) (h₀ : p 0 = 0)
    (hc : D.Transverse i (G i) (A i) p) :
    D.Transverse i (Einstein.metric (w i)) (Einstein.potential (w i)) p := by
  have hz : fromChart p ∈ NullPenrose.Characteristic.Goursat.Transverse.slab d V
      (cover.common i i) :=
    ⟨show p 1 ∈ Icc 0 d by rw [hp.1];exact left_mem_Icc.mpr hd.le,hp.2.1,hp.2.2⟩
  have hr := (H.fixed i _ hz .v (by rw [to_from]; exact h₀)).fixed
  have he := hr.tangent 1 (by decide)
  simp only [to_from,paired,LegPatch.fields,metric_encode] at he
  constructor
  · intro k hk l hl
    rw [he]
    exact hc.metric k hk l hl
  intro k hk
  have ha := hr.form 1 (by decide) k
  simp only [to_from,paired,LegPatch.fields,potential_encode] at ha
  exact ha.trans (hc.potential k hk)

theorem transport_from_pair (R : LegPatch 0 1 O W G A)
    (H : Stereo.Realized L R D.ν d V S f w) (hd : 0 < d) (hv : 0 < V) (i : Bool)
    (hc : ∀ z ∈ LegStrip 1 0 (Icc 0 V) (cover.common i i), z 0 = 0 →
      D.Transverse i (G i) (A i) z) :
    ∀ z ∈ LegStrip 1 0 (Icc 0 V) (cover.common i i),
      D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) z :=
  D.transport L R H hd hv i fun z hz h₀ =>
    D.transverse_from_pair L R H hd i hz h₀ (hc z hz h₀)

end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
