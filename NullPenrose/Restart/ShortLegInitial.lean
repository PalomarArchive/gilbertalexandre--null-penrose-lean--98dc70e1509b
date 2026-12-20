module

public import NullPenrose.Restart.ShortLegRealization

/-!
# The first null derivatives selected by the incoming solution

In the radial construction the optical equations propagate the missing
transverse shear and radiation components. Their initial values follow
from the prescribed tangential data of the opposite leg.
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

theorem companion_metric_at_corner (i : Bool) (hu : p 1 = 0) (hv : p 0 = 0) :
    pdM (D.companionMetric i) p 1 = pdM (D.metric i) p 1 := by
  let C := D.seed i
  have he := congrFun (congrArg MetricJet.first ((C.screen D.ν).jet hv)) 1
  change pdM (D.companionMetric i) p 1 =
    Companion.block (pd 1 (C.screen D.ν).s p) 0 0 at he
  have heq : D.trace i p = C.p p :=
    (D.expansion i hu).symm.trans (D.at_corner i hu hv).2.2.1
  have hh : D.height i p = C.s p := by
    rw [D.height_eq i hu,hv,D.r_zero]
    rfl
  rw [he,C.tangent_rate D.ν (by decide) hv,C.corner_rate hu,
    D.transverse_metric i hu,heq,hh,mul_comm]

theorem companion_form_at_corner (i : Bool) (hu : p 1 = 0) (hv : p 0 = 0) (k : Index) :
    pdA (D.companionPotential i) p 1 k = pdA (D.potential i) p 1 k := by
  let C := D.seed i
  obtain ⟨hx,hy⟩ := (D.at_corner i hu hv).2.2.2.2.2
  rw [D.derivative i hu,ite_eq_left rfl]
  change pdA C.potential p 1 k = D.normal i p k
  fin_cases k
  · change pdA C.potential p 1 0 = -D.P i p
    rw [C.electric_in,P,hv,D.r_zero]
    rfl
  · change pd 1 (fun z => -(z 0 * (C.P z + C.electric z))) p = 0
    simp [pd,hv]
  · change pd 1 C.A p = D.η i p 2
    rw [hx,C.transport_A,(C.start hu).2.1]
  · change pd 1 C.B p = D.η i p 3
    rw [hy,C.transport_B,(C.start hu).2.2]

namespace Developed

variable {D : Data} {d V : ℝ} {S : Sources} {f w : Bool → Slice → Value}
  (h : D.Developed d V S f w)

include h

theorem fixed (hd : 0 ≤ d)
    (hp : p ∈ LegStrip 1 0 (Icc 0 V) (Stereo.cover.common i i)) :
    Fixed .u (D.outgoing i) (w i) (fromChart p) := by
  have hu : (fromChart p).1 = 0 := hp.1
  exact (h.outgoing i (fromChart p)
    ⟨hu.symm ▸ left_mem_Icc.mpr hd,hp.2⟩ hu).fixed

theorem actual (hd : 0 ≤ d)
    (hp : p ∈ LegStrip 1 0 (Icc 0 V) (Stereo.cover.common i i)) :
    Actual (S.data i) D.ν (w i) (fromChart p) := by
  have hu : (fromChart p).1 = 0 := hp.1
  exact (h.physical.physical i (fromChart p) ⟨hu.symm ▸ left_mem_Icc.mpr hd,hp.2⟩).1

/-- Both null faces together give every component of the corner jet,
including the transverse metric and vector potential components. -/
theorem corner_jet (hd : 0 ≤ d) (hV : 0 ≤ V)
    (hu : p 1 = 0) (hv : p 0 = 0) (hx : (fromChart p).2.2 ∈ Stereo.cover.common i i) :
    pdM (Einstein.metric (w i)) p = pdM (D.metric i) p ∧
    pdA (Einstein.potential (w i)) p = pdA (D.potential i) p := by
  have hp : p ∈ LegStrip 1 0 (Icc 0 V) (Stereo.cover.common i i) :=
    ⟨hu,hv.symm ▸ left_mem_Icc.mpr hV,hx⟩
  have hq : fromChart p ∈ slab d V (Stereo.cover.common i i) :=
    ⟨show p 1 ∈ Icc 0 d from hu.symm ▸ left_mem_Icc.mpr hd,hp.2⟩
  have l := h.fixed hd hp
  have r := (h.incoming i _ hq hv).fixed
  constructor
  · funext k
    by_cases hk : k = 1
    · subst k
      have he := r.tangent 1 (by decide)
      erw [to_from,Data.incoming,metric_encode] at he
      exact he.trans (D.companion_metric_at_corner i hu hv)
    have he := l.tangent k hk
    rw [to_from,Data.outgoing,metric_encode] at he
    exact he
  ext k j
  by_cases hk : k = 1
  · subst k
    have he := r.form 1 (by decide) j
    erw [to_from,Data.incoming,potential_encode] at he
    exact he.trans (D.companion_form_at_corner i hu hv j)
  have he := l.form k hk j
  rw [to_from,Data.outgoing,potential_encode] at he
  exact he

end Developed

end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
