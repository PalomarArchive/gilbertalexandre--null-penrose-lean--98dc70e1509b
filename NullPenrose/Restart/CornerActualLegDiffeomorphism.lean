module

public import NullPenrose.Restart.CornerActualLegHomeomorphism
public import NullPenrose.Restart.CornerActualLegScales

/-!
# Product collar diffeomorphism with the exact affine cut map
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar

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

open Chart.Einstein

/-- A single diffeomorphism on a product collar. Both directions
are smooth in all overlapping pairs of global stereographic charts. -/
structure Diffeomorphism (χ : Bool → Spacetime → Spacetime)
    (b : ℝ) (l u : Stereo.Sphere → ℝ) (D : Set Plane) (K : Set ℝ)
    (δ : ℝ) (V : Set ℝ) (E : OpenPartialHomeomorph Site Site) : Prop where
  positive : 0 < δ
  opened : IsOpen V
  contains : K ⊆ V
  source : E.source = band δ V
  smooth : Smooth E
  smooth_inv : Smooth E.symm
  graph : ∀ x ∈ cut K, E x = reversal b l u x
  charts : ∀ i p, p ∈ Stereo.LegStrip 1 0 K D →
    coordinates i ∘ E ∘ event i =ᶠ[𝓝 p] χ i

variable {ν a b : ℝ} {O J : Set ℝ} {D : Set Plane}
    {G : Stereo.MetricFamily} {A : Stereo.PotentialFamily}
    {χ : Bool → Spacetime → Spacetime} {w : Bool → Slice → Value}
    {l u : Stereo.Sphere → ℝ} {i j : Bool} {x : Site} {p : Spacetime}

variable (h : Normalized w (reversed w b l u) ν a O J D G A χ)
include h

theorem diffeomorphism (hl : Factor l) (hu : Factor u)
    {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ O) :
    ∃ δ V E, Diffeomorphism χ b l u D K δ V E := by
  obtain ⟨δ,hδ,V,hV,hKV,E,hE,he,hs,hi⟩ := compact_diffeomorphism h hl hu hK hk
  refine ⟨δ,V,E,hδ,hV,hKV,hE,hs,hi,fun z hz => ?_,fun i p hp => ?_⟩
  · rw [he]
    exact on_cut h ⟨hz.1,hk hz.2.1,hz.2.2⟩
  have hx : event i p ∈ cut O := ⟨hp.1,hk hp.2.1,mem_univ _⟩
  have ha : legal D i (event i p) := by
    refine ⟨event_mem _ _,?_⟩
    rw [event,Stereo.angular_point]
    exact hp.2.2
  have ht := transition_chart h hx ha
  rw [coordinates_event] at ht
  rw [he]
  exact ht

omit h

namespace Diffeomorphism

variable {K V : Set ℝ} {δ : ℝ} {E : OpenPartialHomeomorph Site Site}
    (e : Diffeomorphism χ b l u D K δ V E)

include e

theorem domain (hx : x ∈ cut K) : x ∈ E.source := by
  rw [e.source]
  have hx₀ : x.1 = 0 := hx.1
  exact ⟨by rw [hx₀]; exact ⟨neg_lt_zero.mpr e.positive,e.positive⟩,e.contains hx.2.1,hx.2.2⟩

theorem range (hx : x ∈ cut K) : reversal b l u x ∈ E.target :=
  e.graph x hx ▸ E.map_source (e.domain hx)

theorem inverse (hx : x ∈ cut K) : E.symm (reversal b l u x) = x := by
  rw [← e.graph x hx,E.left_inv (e.domain hx)]

end Diffeomorphism


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
