module

public import NullPenrose.Restart.CornerActualLegJets
public import NullPenrose.Restart.CornerTwoScale

/-!
# Physical vacuum in the entire affine neighborhood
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

open Stereo Quasilinear.Wave

variable {Y : OpenPartialHomeomorph Site Site} {w y : Bool → Slice → Value}
    {ν a b d V : ℝ} {l u : Sphere → ℝ} {s₀ s₁ s₂ sTop A H H' V' ε : ℝ}
    {W O J I : Set ℝ} {G : MetricFamily} {T : PotentialFamily} {D : Set Plane}

def Bare (ν ε : ℝ) (W : Set ℝ) (z : Bool → Slice → Value) : Prop :=
  ∀ i q, q.1 ∈ Ioo (-ε) ε → q.2.1 ∈ W →
    exterior (potential (z i)) (toChart q) = 0 ∧
    RadialChart.ricci (metric (z i)) (toChart q) = (-3*ν) • metric (z i) (toChart q)

theorem PhysicalCollar.bare {L : LegPatch 1 0 O D G T}
    (hc : PhysicalCollar Y s₁ s₂ sTop u b d V ε W) (hs : Collared L ν b d V w)
    (hv : VacuumRegion ν b d V w) : Bare ν ε W (pulled Y w) := by
  intro i q h₁ h₂
  have hx : event i (toChart q) ∈ band ε W := by
    rw [event,from_to]
    exact ⟨h₁,h₂,mem_univ _⟩
  let j := selected (Y (event i (toChart q))).2.2
  have hj : Y (event i (toChart q)) ∈ valid j := valid_selected _
  have hq : fromChart (expression Y i j (toChart q)) ∈ collar b d V univ := by
    have hy := hc.lands hx
    rw [← event_expression hj] at hy
    exact ⟨hy.1,hy.2.1,mem_univ _⟩
  have he := (pulled_maxwell hc.smooth hc.smooth_inv hs.coherent
    (hc.domain hx) hj (hs.smooth j _ hq) (hs.physical j _ hq)).self_of_nhds
  have hz := (hv j _ hq).2.1
  rw [to_from] at hz
  rw [pullMetric,hz,Matrix.mul_zero,Matrix.zero_mul] at he
  have hp := hc.solved hs
  exact ⟨he,Vacuum.ricci (hp.smooth i q h₁ h₂) (hp.physical i q h₁ h₂) he⟩

/-- A solution on one open cylinder in the original affine parameter, with
all-order recovery on the two overlapping compact angular cores. -/
structure Recovered (ν s₀ s₁ s₂ : ℝ) (l : Sphere → ℝ)
    (w : Bool → Slice → Value) (ε : ℝ) (W : Set ℝ) (z : Bool → Slice → Value)
    : Prop extends Solved ν ε W z where
  contains : Icc s₁ s₂ ⊆ W
  jets : ∀ s ∈ Icc s₁ s₂, ∀ i x, x ∈ cover.common i i →
    Agreement z w s₀ l i (toChart (0,s,x))

theorem recover_extension (hl : Factor l) (hu : Factor u)
    (h : Extended w (reversed w (sTop - s₀) l u) ν V V' I y b d)
    (hm : Margins (sTop - s₀) (sTop - s₁) A l u H H' V V') (hs₂ : s₂ < sTop) :
    ∃ ε W z, Recovered ν s₀ s₁ s₂ l w ε W z ∧ (VacuumRegion ν b d V y → Bare ν ε W z) := by
  obtain ⟨a,O,J,D,G,T,χ,hO,_,hn,_,_,hc⟩ := h
  have ho : Icc 0 V ⊆ O := Subset.trans (Icc_subset_Icc_right hm.new_extra.le) hO
  obtain ⟨δ,U,E,he,ε,W,hW⟩ := physical_collar hn hl hu hm ho hs₂ hc.negative hc.positive
  exact ⟨ε,W,_,⟨hW.solved hc,hW.contains,fun _ hs i _ hx =>
    agreement hl hu hn hc he hm ho hs₂ hs i
      (hn.long.covers i (subset_closure (cover.common_subset i i hx).1))⟩,hW.bare hc⟩


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
