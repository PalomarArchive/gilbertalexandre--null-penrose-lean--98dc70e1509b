module

public import NullPenrose.Restart.CornerActualLegDiffeomorphism

/-!
# Restoring the physical affine parameter on the entire cylinder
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

variable {E F : OpenPartialHomeomorph Site Site} {l u : Stereo.Sphere → ℝ}

theorem Smooth.trans (he : Smooth E) (hf : Smooth F) : Smooth (E.trans F) := by
  intro x hx i j hi hj
  let k := selected (E x).2.2
  have hk : E x ∈ valid k := valid_selected _
  have ht : ContDiffAt ℝ ∞ (coordinates j ∘ F ∘ event k)
      ((coordinates k ∘ E ∘ event i) (coordinates i x)) := by
    simp only [Function.comp_apply,event_coordinates hi]
    exact hf (E x) hx.2 k j hk hj
  have hc := ht.comp _ (he x hx.1 i k hi hk)
  refine hc.congr_of_eventuallyEq ?_
  have hE := E.continuousAt hx.1
  have hy : Tendsto (event i) (𝓝 (coordinates i x)) (𝓝 x) := by
    simpa only [event_coordinates hi] using (event_continuous i).tendsto (coordinates i x)
  filter_upwards [(hE.tendsto.comp hy).eventually ((valid_open k).eventually_mem hk)] with p hp
  have hpe : E (event i p) ∈ valid k := hp
  simp only [Function.comp_apply,event_coordinates hpe]
  rfl

def oldCoordinates (s₀ : ℝ) (l : Stereo.Sphere → ℝ) (x : Site) : Site :=
  (l x.2.2 * x.1,(x.2.1 - s₀) / l x.2.2,x.2.2)

def physicalCoordinates (s₀ : ℝ) (l : Stereo.Sphere → ℝ) (x : Site) : Site :=
  (x.1 / l x.2.2,s₀ + x.2.1 * l x.2.2,x.2.2)

def parameter (s₀ : ℝ) (hl : Factor l) : Site ≃ₜ Site where
  toFun := oldCoordinates s₀ l
  invFun := physicalCoordinates s₀ l
  left_inv x := by
    simp [oldCoordinates,physicalCoordinates,(hl.positive x.2.2).ne']
  right_inv x := by
    have hh : l x.2.2 * (x.1 / l x.2.2) = x.1 := by
      rw [mul_comm,div_mul_cancel₀ _ (hl.positive x.2.2).ne']
    simp [oldCoordinates,physicalCoordinates,(hl.positive x.2.2).ne',hh]
  continuous_toFun := by
    have h := hl.continuous.comp (show Continuous (fun y : Site => y.2.2) from continuous_snd.snd)
    exact (h.mul continuous_fst).prodMk (((continuous_snd.fst.sub continuous_const).div h
      (fun _ => (hl.positive _).ne')).prodMk continuous_snd.snd)
  continuous_invFun := by
    have h := hl.continuous.comp (show Continuous (fun y : Site => y.2.2) from continuous_snd.snd)
    exact (continuous_fst.div h (fun _ => (hl.positive _).ne')).prodMk
      ((continuous_const.add (continuous_snd.fst.mul h)).prodMk continuous_snd.snd)

theorem chart_factor (hl : Factor l) (i : Bool) :
    ContDiff ℝ ∞ (fun p : Spacetime => l (event i p).2.2) :=
  (hl.smooth i).comp fromChart.contDiff.snd.snd

theorem angular_transition {x : Site} {i j : Bool} (hi : x ∈ valid i) (hj : x ∈ valid j) :
    ContDiffAt ℝ ∞ (fun p : Spacetime => Stereo.angular j (event i p).2.2) (coordinates i x) := by
  have he : (fun p : Spacetime => Stereo.angular j (event i p).2.2) =
      fun p => (fromChart (Stereo.Φ i j p)).2.2 := by
    funext p
    rw [Stereo.Φ,from_to]
    rfl
  rw [he]
  exact (fromChart.contDiff.contDiffAt.comp _ (Stereo.Global.smooth (in_domain hi hj))).snd.snd

theorem parameter_smooth (s₀ : ℝ) (hl : Factor l) :
    Smooth (parameter s₀ hl).toOpenPartialHomeomorph := by
  intro x _ i j hi hj
  have h := (chart_factor hl i).contDiffAt (x := coordinates i x)
  have hu := fromChart.contDiff.contDiffAt (n := ∞) (x := coordinates i x)
  have ha := angular_transition (i := i) (j := j) hi (show x ∈ valid j from hj)
  exact toChart.contDiff.contDiffAt.comp _ ((h.mul hu.fst).prodMk
    (((hu.snd.fst.sub contDiffAt_const).div h (hl.positive _).ne').prodMk ha))

theorem parameter_smooth_inv (s₀ : ℝ) (hl : Factor l) :
    Smooth (parameter s₀ hl).toOpenPartialHomeomorph.symm := by
  intro x _ i j hi hj
  have h := (chart_factor hl i).contDiffAt (x := coordinates i x)
  have hu := fromChart.contDiff.contDiffAt (n := ∞) (x := coordinates i x)
  have ha := angular_transition (i := i) (j := j) hi (show x ∈ valid j from hj)
  exact toChart.contDiff.contDiffAt.comp _ ((hu.fst.div h (hl.positive _).ne').prodMk
    ((contDiffAt_const.add (hu.snd.fst.mul h)).prodMk ha))

/-- In the old affine chart the transverse coordinate rescales
reciprocally, so the two coordinate generators keep pairing to −1. -/
def physical (E : OpenPartialHomeomorph Site Site) (s₀ : ℝ) (hl : Factor l) :
    OpenPartialHomeomorph Site Site :=
  E.trans (parameter s₀ hl).toOpenPartialHomeomorph.symm

theorem physical_smooth {χ : Bool → Spacetime → Spacetime} {D : Set Plane}
    {K V : Set ℝ} {b δ s₀ : ℝ} (hl : Factor l)
    (he : Diffeomorphism χ b l u D K δ V E) :
    Smooth (physical E s₀ hl) ∧ Smooth (physical E s₀ hl).symm :=
  ⟨he.smooth.trans (parameter_smooth_inv _ hl), (parameter_smooth s₀ hl).trans he.smooth_inv⟩

theorem physical_at {χ : Bool → Spacetime → Spacetime} {D : Set Plane}
    {K V : Set ℝ} {b δ s₀ t : ℝ} {y : Stereo.Sphere} (hl : Factor l)
    (he : Diffeomorphism χ b l u D K δ V E) (ht : t ∈ K) :
    physical E s₀ hl (0,t,y) = (0,s₀ + (b - t * u y),y) := by
  change physicalCoordinates s₀ l (E _) = _
  rw [he.graph (0,t,y) ⟨rfl,ht,mem_univ _⟩]
  simp only [physicalCoordinates,reversal,zero_div,div_mul_cancel₀ _ (hl.positive y).ne']


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
