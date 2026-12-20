module

public import NullPenrose.Restart.CornerEinsteinSlab

/-!
# Finite Einstein–Maxwell development in the original coordinates
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Einstein

open scoped Matrix.Norms.Operator

variable {B : GaugeData} {ν V : ℝ} {K : Set Plane} {Z : Set Slice}
    {g : Coord → Mat} {a : Coord → Coord}

/-- Component data on both null legs, with the gauge conditions imposed
only there. -/
structure AxisData (B : GaugeData) (ν : ℝ) (g : Coord → Mat)
    (a : Coord → Coord) (p : Slice) : Prop where
  nonsingular : IsUnit (g (toChart p))
  canonical : Canonical (GaugeWave.tensor g p)
  reduced : ReducedAt g (exterior a) ν (B.C g) (B.Υ g a) (toChart p)
  wave : B.C g (toChart p) = 0
  lorenz : B.Υ g a (toChart p) = 0

theorem axis_iff {f : Slice → Value} (hf : ContDiff ℝ ∞ f) :
    Initial B ν f Z ↔
      ∀ p ∈ Z, p ∈ axes → AxisData B ν (metric f) (potential f) p := by
  have ht (p) : GaugeWave.tensor (metric f) p = symbol (p,f p) := symbol_eq f p
  constructor
  · intro h p hp ha
    obtain ⟨hd,hc,he⟩ := h.1 p hp ha
    have hz := h.2 p hp ha
    have hi := (metric_unit f p).mp hd
    exact ⟨hi,by rw [ht]; exact hc,(system_iff B ν hf p hi).mpr he,
      congrArg Prod.fst hz,congrArg Prod.snd hz⟩
  intro h
  constructor
  · intro p hp ha
    have hm := h p hp ha
    have hc := hm.canonical
    rw [ht] at hc
    exact ⟨(metric_unit f p).mpr hm.nonsingular,hc,
      (system_iff B ν hf p hm.nonsingular).mp hm.reduced⟩
  intro p hp ha
  exact Prod.ext (h p hp ha).wave (h p hp ha).lorenz

def Match (g G : Coord → Mat) (a A : Coord → Coord) (q : Coord) : Prop :=
  G q = g q ∧ A q = a q ∧ pdM G q = pdM g q ∧ pdA A q = pdA a q

theorem match_jet {f u : Slice → Value} {p : Slice}
    (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (he : u p = f p) (hd : fderiv ℝ u p = fderiv ℝ f p) :
    Match (metric f) (metric u) (potential f) (potential u) (toChart p) := by
  have h₁ : first u p = first f p := by
    funext i
    rw [first,first,Transverse.D,Transverse.D,hd]
  simp only [Match,metric_first hu,metric_first hf,potential_first hu,potential_first hf,
    h₁,metric,potential,from_to,he,and_self]

/-- A smooth development on a nonzero slab, from the restricted reduced
equations and the two zero gauge traces. The metric and potential agree
through their full first derivatives on the two legs. -/
theorem development (hg : matrixSmooth g) (hs : ∀ q, (g q).IsSymm)
    (ha : ContDiff ℝ ∞ a) (hV : 0 < V) (ho : IsOpen Z)
    (h : ∀ p ∈ Z, p ∈ axes → AxisData B ν g a p)
    (hk : IsCompact K) (hz : longLeg V K ⊆ Z) :
    ∃ G A, matrixSmooth G ∧ (∀ q, (G q).IsSymm) ∧ ContDiff ℝ ∞ A ∧
      ∃ d > 0, ∀ p ∈ slab d V K,
        Lorentzian (G (toChart p)) ∧ EinsteinMaxwellAt G (exterior A) ν (toChart p) ∧
        B.C G (toChart p) = 0 ∧ B.Υ G A (toChart p) = 0 ∧
        (p ∈ axes → Match g G a A (toChart p)) := by
  have hf := encode_smooth hg ha hs
  have hi : Initial B ν (encodeField g a hs) Z := by
    rw [axis_iff hf,metric_encode,potential_encode]
    exact h
  obtain ⟨u,hu,he⟩ := goursat hf hV ho hi hk hz
  obtain ⟨d,hd,hd'⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨metric u,potential u,metric_smooth hu,fun _ => metric_symm _,
    potential_smooth hu,d,hd',?_⟩
  intro p hp
  obtain ⟨hc,hh⟩ := hd p hp
  refine ⟨hc.signature,hc.physical,hc.wave,hc.lorenz,fun hx => ?_⟩
  have he' := match_jet hf hu (hh hx).1 (hh hx).2
  rw [metric_encode,potential_encode] at he'
  exact he'

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
