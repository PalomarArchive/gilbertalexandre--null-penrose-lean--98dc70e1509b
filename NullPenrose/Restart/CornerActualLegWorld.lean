module

public import NullPenrose.Restart.CornerActualLegDevelopment
public import NullPenrose.Restart.StereoTensors

/-!
# A smooth spacetime and global tensors on the physical cylinder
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
open scoped Manifold

variable {w z : Bool → Slice → Value} {ν s₀ s₁ s₂ sTop sMax ε : ℝ}
    {l u : Sphere → ℝ} {W O : Set ℝ} {G K : MetricFamily} {A η : PotentialFamily}

/-- An open product of the physical segment and a common transverse interval. -/
def Solved.region (h : Solved ν ε W z) : TopologicalSpace.Opens World :=
  World.box (Ioo (-ε) ε) W isOpen_Ioo h.opened

theorem Solved.charts (h : Solved ν ε W z) : World.Charts h.region ν z :=
  ⟨h.coherent,fun i _ hp => ⟨h.smooth i _ hp.1 hp.2,h.physical i _ hp.1 hp.2⟩⟩

theorem Recovered.covers (h : Recovered ν s₀ s₁ s₂ l w ε W z)
    {s : ℝ} (hs : s ∈ Icc s₁ s₂) (x : Sphere) : World.event 0 s x ∈ h.region :=
  ⟨⟨neg_lt_zero.mpr h.positive,h.positive⟩,h.contains hs⟩

def Solved.spacetime (h : Solved ν ε W z) : World.Solution h.region ν := h.charts.intrinsic

theorem Solved.metric_components (h : Solved ν ε W z) (i : Bool) :
    World.matrix h.spacetime.metric i = metric (z i) := (h.charts.intrinsic_components i).1

theorem Solved.potential_components (h : Solved ν ε W z) (i : Bool) :
    World.components h.spacetime.potential i = potential (z i) :=
  (h.charts.intrinsic_components i).2.1

theorem Solved.field_components (h : Solved ν ε W z) (i : Bool) {p : Spacetime}
    (hp : (World.chart i).symm p ∈ h.region) :
    World.matrix h.spacetime.field i =ᶠ[𝓝 p] exterior (potential (z i)) := by
  rw [← h.potential_components i]
  exact h.spacetime.exact_field i p hp

/-- Vacuum means that the global alternating tensor vanishes and every
chart obeys the vacuum Einstein equation with the same cosmological constant. -/
def EmptyField {B : TopologicalSpace.Opens World} (M : World.Solution B ν) : Prop :=
  (∀ x ∈ B, M.field x = 0) ∧
    ∀ i p, (World.chart i).symm p ∈ B →
      RadialChart.ricci (World.matrix M.metric i) p = (-3*ν) • World.matrix M.metric i p

theorem Solved.emptyField (h : Solved ν ε W z) (hv : Bare ν ε W z) :
    EmptyField h.spacetime := by
  have he (i : Bool) (p : Spacetime) (hp : (World.chart i).symm p ∈ h.region) :
      exterior (potential (z i)) p = 0 ∧
      RadialChart.ricci (metric (z i)) p = (-3*ν) • metric (z i) p := by
    simpa only [to_from] using hv i (fromChart p) hp.1 hp.2
  constructor
  · intro x hx
    let i := World.index x
    have hp : (World.chart i).symm (World.chart i x) ∈ h.region := by
      rwa [(World.chart i).left_inv (World.at_index x)]
    change World.bilinearMap (exterior (potential (z i)) (World.chart i x)) = 0
    rw [(he _ _ hp).1,map_zero]
  intro i p hp
  rw [h.metric_components]
  exact (he i p hp).2

def TensorJets {B : TopologicalSpace.Opens World} (M : World.Solution B ν)
    (s₀ s₁ s₂ : ℝ) (l : Sphere → ℝ) (w : Bool → Slice → Value) : Prop :=
  ∀ s ∈ Icc s₁ s₂, ∀ i x, x ∈ cover.common i i → ∀ n,
    iteratedFDeriv ℝ n (World.matrix M.metric i) (toChart (0,s,x)) =
      iteratedFDeriv ℝ n (pullMetric (old s₀ l i) (metric (w i))) (toChart (0,s,x)) ∧
    iteratedFDeriv ℝ n (World.matrix M.field i) (toChart (0,s,x)) =
      iteratedFDeriv ℝ n (pullMetric (old s₀ l i) (exterior (potential (w i)))) (toChart (0,s,x))

theorem Recovered.tensor_jets (h : Recovered ν s₀ s₁ s₂ l w ε W z) :
    TensorJets h.spacetime s₀ s₁ s₂ l w := by
  intro s hs i x hx n
  have hp : (World.chart i).symm (toChart (0,s,x)) ∈ h.region :=
    ⟨⟨neg_lt_zero.mpr h.positive,h.positive⟩,h.contains hs⟩
  rw [h.metric_components,((h.field_components i hp).iteratedFDeriv ℝ n).eq_of_nhds]
  exact h.jets s hs i x hx n

theorem intrinsic_development (h : Seed.Long ν O G A) (k : Seed.Free G K η)
    (hl : Factor l) (hu : Factor u) (ha : s₀ < sTop) (h₁₂ : s₁ ≤ s₂) (hs₂ : s₂ < sTop)
    (h₁ : (sTop - s₀) * oscillation l < sMax - s₀)
    (h₂ : (sTop - s₁) * oscillation u < sTop - s₀)
    (hO : Ico 0 ((sMax - s₀) / upper l) ⊆ O) (hr : PrescribedReadings G (sTop - s₀) l u) :
    ∃ U H w, (sTop - s₀) / lower l < H ∧ Icc 0 H ⊆ O ∧ Seed.FirstSlab ν U H G K A η w ∧
      ∃ ε > 0, ∃ W : Set ℝ, ∃ ho : IsOpen W, Icc s₁ s₂ ⊆ W ∧
      ∃ M : World.Solution (World.box (Ioo (-ε) ε) W isOpen_Ioo ho) ν,
        TensorJets M s₀ s₁ s₂ l w ∧ (A = 0 → η = 0 → EmptyField M) := by
  obtain ⟨U,H,w,ε,W,z,hH,hW,hf,hz,hv⟩ := development h k hl hu ha h₁₂ hs₂ h₁ h₂ hO hr
  exact ⟨U,H,w,hH,hW,hf,ε,hz.positive,W,hz.opened,hz.contains,hz.spacetime,hz.tensor_jets,
    fun hA hη => hz.emptyField (hv hA hη).2⟩


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
