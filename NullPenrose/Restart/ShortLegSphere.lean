module

public import NullPenrose.Restart.ShortLegTransport

/-!
# Full-sphere coverage of the optical readings

Each physical direction and radius is represented by one of the two
stereographic patches on which both the field equations and all the
cylinder readings have been established.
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

theorem angular_cover (x : Direction) (hx : x ⬝ᵥ x = 1) (v : ℝ) :
    ∃ i p, p 0 = v ∧ p 1 = 0 ∧ (RadialChart.chart (Stereo.pole i) p).2.2 = x ∧
      ![p 2,p 3] ∈ Stereo.cover.common i i ∧
      (fromChart p).2.2 ∈ Stereo.cover.common i i := by
  obtain ⟨i,h⟩ := Stereo.core_covers (⟨x,hx⟩ : Sphere)
  have hi := interior_subset h
  let p := RadialChart.coords (Stereo.pole i) (v,0,x)
  have he : RadialChart.chart (Stereo.pole i) p = (v,0,x) :=
    RadialChart.chart_coords (pole_sq i) hx (core_inside i hi).1
  refine ⟨i,p,rfl,rfl,congrArg (fun q : Event => q.2.2) he,
    ⟨⟨x,hx⟩,⟨hi,hi⟩,?_⟩,⟨⟨x,hx⟩,⟨hi,hi⟩,?_⟩⟩
  · ext k
    fin_cases k <;> rfl
  ext k
  fin_cases k <;> rfl

namespace Developed

variable {D : Data} {d V : ℝ} {S : Sources} {f w : Bool → Slice → Value}
  (h : D.Developed d V S f w)

include h

theorem e1_sphere (hd : 0 < d) (hV : 0 < V) {x : Direction} (hx : x ⬝ᵥ x = 1)
    {v : ℝ} (hv : v ∈ Icc 0 V) :
    ∃ i p, p 0 = v ∧ p 1 = 0 ∧ (RadialChart.chart (Stereo.pole i) p).2.2 = x ∧
      ![p 2,p 3] ∈ Stereo.cover.common i i ∧
      D.r (p 0) = D.r₀ + v ∧
      Lorentzian (Einstein.metric (w i) p) ∧
      EinsteinMaxwellAt (Einstein.metric (w i)) (exterior (Einstein.potential (w i))) D.ν p ∧
      D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) p := by
  obtain ⟨i,p,h₀,h₁,he,hi,hx⟩ := angular_cover x hx v
  have ht : p 0 ∈ Icc 0 V := h₀.symm ▸ hv
  have hz : fromChart p ∈ slab d V (Stereo.cover.common i i) :=
    ⟨show p 1 ∈ Icc 0 d from h₁.symm ▸ left_mem_Icc.mpr hd.le,ht,hx⟩
  obtain ⟨hl,hp⟩ := h.physical_at hz
  exact ⟨i,p,h₀,h₁,he,hi,by rw [h₀,D.r_eq (D.interval_contains V hv)],
    hl,hp,h.e1 hd hV i _ ⟨h₁,ht,hx⟩⟩

theorem e1_radius (hd : 0 < d) (hV : 0 < V) {x : Direction} (hx : x ⬝ᵥ x = 1)
    {r : ℝ} (hr : r ∈ Icc D.r₀ (D.r₀ + V)) :
    ∃ i p, p 0 = r - D.r₀ ∧ p 1 = 0 ∧ (RadialChart.chart (Stereo.pole i) p).2.2 = x ∧
      ![p 2,p 3] ∈ Stereo.cover.common i i ∧ D.r (p 0) = r ∧
      Lorentzian (Einstein.metric (w i) p) ∧
      EinsteinMaxwellAt (Einstein.metric (w i)) (exterior (Einstein.potential (w i))) D.ν p ∧
      D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) p := by
  have ht : r - D.r₀ ∈ Icc 0 V := ⟨sub_nonneg.mpr hr.1,by linarith [hr.2]⟩
  simpa only [show D.r₀ + (r - D.r₀) = r by ring] using h.e1_sphere hd hV hx ht

end Developed

end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
