module

public import NullPenrose.Restart.ShortLegSphere
public import NullPenrose.Restart.CornerGlobalHorizon

/-!
# Coherent physical fields on both stereographic planes

The smooth chart extension agrees with the constructed solution to first
order throughout the physical leg. This retains the optical and Maxwell
readings, including on both endpoint sections.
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
open Stereo.Global

namespace LongLeg.Data

variable (D : Data)

theorem E1.transfer {D : Data} {w u : Slice → Value} {q : Slice}
    (h : D.E1 i (Einstein.metric u) (Einstein.potential u) (toChart q))
    (hw : ContDiffAt ℝ ∞ w q) (hu : ContDiffAt ℝ ∞ u q)
    (h₀ : w q = u q) (h₁ : Chart.first w q = Chart.first u q) :
    D.E1 i (Einstein.metric w) (Einstein.potential w) (toChart q) := by
  have hm : Einstein.metric w (toChart q) = Einstein.metric u (toChart q) := by
    rw [Einstein.metric,Einstein.metric,from_to,h₀]
  have ha : Einstein.potential w (toChart q) = Einstein.potential u (toChart q) := by
    rw [Einstein.potential,Einstein.potential,from_to,h₀]
  have hd : pdM (Einstein.metric w) (toChart q) = pdM (Einstein.metric u) (toChart q) := by
    rw [metric_first_at hw,metric_first_at hu,h₁]
  have hf : pdA (Einstein.potential w) (toChart q) = pdA (Einstein.potential u) (toChart q) := by
    rw [potential_first_at hw,potential_first_at hu,h₁]
  refine ⟨hm.trans h.metric,ha.trans h.potential,?_,?_,?_,?_,?_⟩
  · rw [hd,h.affine]
  · rw [hd]
    exact h.torsion
  · rw [hd,hm]
    exact h.outgoing
  · rw [hd,hm]
    exact h.incoming
  rw [exterior_eq,hf,← exterior_eq]
  exact h.field

theorem E1.congr {D : Data} {w u : Slice → Value} {q : Slice}
    (h : D.E1 i (Einstein.metric u) (Einstein.potential u) (toChart q))
    (hw : ContDiffAt ℝ ∞ w q) (hu : ContDiffAt ℝ ∞ u q)
    (he : ∀ n, iteratedFDeriv ℝ n w q = iteratedFDeriv ℝ n u q) :
    D.E1 i (Einstein.metric w) (Einstein.potential w) (toChart q) := by
  apply h.transfer hw hu
  · rw [← iteratedFDeriv_zero_apply (𝕜 := ℝ) (m := fun _ => 0) (f := w) (x := q),
      he,iteratedFDeriv_zero_apply]
  funext i
  have ht := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := w) (x := q) (fun _ => axis i)
  rw [he,iteratedFDeriv_one_apply] at ht
  exact ht.symm

namespace Developed

variable {D : Data} {d V : ℝ} {S : Sources} {f w : Bool → Slice → Value}
  (h : D.Developed d V S f w)

include h

theorem global_e1 (hd : 0 < d) (hv : 0 < V) (i : Bool)
    (hp : p ∈ LegStrip 1 0 (Icc 0 V) (Stereo.cover.common i i)) :
    D.E1 i (Einstein.metric (globalField w i)) (Einstein.potential (globalField w i)) p := by
  have hs : fromChart p ∈ slab d V (Stereo.cover.common i i) :=
    ⟨show p 1 ∈ Icc 0 d from hp.1.symm ▸ left_mem_Icc.mpr hd.le,hp.2⟩
  have he := h.e1 hd hv i p hp
  rw [← to_from p] at he ⊢
  exact he.congr (globalField_smooth h.physical.reduced.smooth i).contDiffAt
    (h.physical.reduced.smooth i).contDiffAt (globalField_jets_on_core h.physical hd hv hs)

theorem global_horizon (hd : 0 < d) (hv : 0 < V) (i : Bool) {q : Slice}
    (hu : q.1 = 0) (ht : q.2.1 ∈ Icc 0 V) :
    Horizon (globalField w i) q ∧ TorsionFree (globalField w i) q :=
  ⟨globalField_horizon h.pair hd hv (D.interval_contains V) D.positive_screen (D.equations _)
      i hu ht,
    globalField_torsionFree h.pair hd hv i hu ht (fun j _ _ a _ => D.mixed j _ a)⟩

end Developed

/-- A single coherent pair of chart fields satisfying the physical
equations even off the compact angular cores. These source-free fields
retain the radial data and the first derivatives on the entire leg. -/
theorem global_realization {V : ℝ} (hv : 0 < V) :
    ∃ d > 0, ∃ w : Bool → Slice → Value, Coherent w ∧ (∀ i, ContDiff ℝ ∞ (w i)) ∧
      (∀ i, ∀ q : Slice, q.1 ∈ Icc 0 d → q.2.1 ∈ Icc 0 V → Stereo.Global.Physical D.ν (w i) q) ∧
      (∀ i, ∀ q : Slice, q.1 = 0 → q.2.1 ∈ Icc 0 V →
        Horizon (w i) q ∧ TorsionFree (w i) q) ∧
      ∀ i, ∀ z ∈ LegStrip 1 0 (Icc 0 V) (Stereo.cover.common i i),
        D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) z := by
  obtain ⟨d,hd,S,f,w,h⟩ := D.realize hv
  exact ⟨d,hd,globalField w,globalField_coherent w,globalField_smooth h.physical.reduced.smooth,
    fun i _ hu ht => globalField_physical h.physical hd hv i hu ht,
    fun i _ hu ht => h.global_horizon hd hv i hu ht,
    fun i _ hp => h.global_e1 hd hv i hp⟩

end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
