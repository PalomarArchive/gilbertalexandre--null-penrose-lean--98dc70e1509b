module

public import NullPenrose.Uniformization.BondiLocalRadii
public import NullPenrose.Uniformization.BondiPhysicalLocality
public import NullPenrose.Uniformization.BondiAboveLimits

/-!
# Rest equality from a spacetime collar of the physical null sheet

Neither the gauge nor the equations are imposed below the initial graph.
The metric is extended for the proof only. Both limits and all quantities in
the exterior comparison are then returned to the original geometric fields.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Reading Luminosity NullPenrose.Potential.Schauder

namespace Locality

variable {X Y : Luminosity.Fields} {C : Cut} {M N : Sachs.Metric}
    {W U : EM.TwoForm} {p : Ex} {B : Four}

theorem measurements (g : M.Agrees N C) (f : X.MatchesAbove Y C)
    (h : Strong.Measurements N Y p B) : Strong.Measurements M X p B := by
  obtain ⟨h₁,h₂,⟨e,he⟩,h₃,h₄⟩ := h
  refine ⟨h₁.congr' f.normalized.symm,h₂.congr' g.moments.symm,⟨e,(f.aligned p e).mpr he⟩,?_,?_⟩
  · intro a ha t
    exact (h₃ a ((f.aligned p a).mp ha) t).congr' (f.physical _ _ t).symm
  intro m hm hM
  apply h₄ m hm
  refine hM.congr' ?_
  filter_upwards [g.mass] with t ht
  rw [ht]

open scoped ContDiff

def Schwarzschild (C : Cut) (X : Luminosity.Fields) (B : Four) :=
  (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Vacuum X C ∧
    ∃ O : Observer, (action O B).2 = 0 ∧
      ∃ (Z : Test uncharged) (ψ : V3 → ℝ), Z.a = C.areaRadius ∧
        ContDiff ℝ ∞ Z.b ∧ ContDiff ℝ ∞ ψ ∧ Matches C O X Z ψ

theorem schwarzschild (d : SkyFamily.Differentiated X) (e : SkyFamily.Differentiated Y)
    (h : X.IdenticalAbove Y C)
    (hg : ∀ x : Sph, Compact.graphPressure X C (pt x) = Compact.graphPressure Y C (pt x)) :
    Schwarzschild C X B ↔ Schwarzschild C Y B := by
  simp only [Schwarzschild,hg,vacuum h,matching _ d e h]

end Locality

open scoped ContDiff

namespace OnGraph

variable {X : Luminosity.Fields} {M : Sachs.Metric} {C : Cut}
  (H : M.Measured X C) (P : Falloff X) (p : Ex) (hn : M.profiles.Normalized)
  (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x)) {W U : EM.TwoForm}
  (hC : ContDiff ℝ ∞ C.radius) (hY : ContDiff ℝ ∞ P.leading) (hk : Conormal X)

def Conclusion (M : Sachs.Metric) (X : Luminosity.Fields) (C : Cut) (p : Ex) (B : Four) :=
  let L := sqrt (‖B.2‖^2 + (C.areaRadius/2)^2)
  Strong.Measurements M X p B ∧ ‖B.2‖ < B.1 ∧ L ≤ B.1 ∧
    (B.1 = L ↔ Locality.Schwarzschild C X B) ∧
    ∀ W U, Light.PhysicalAbove M X C W U →
      let Q := Light.total C W U
      let r := max C.areaRadius Q
      let L' := sqrt (‖B.2‖^2 + ((r + Q^2/r)/2)^2)
      L' ≤ B.1 ∧ (B.1 = L' ↔ SmoothPullback C X B W U) ∧ (C.areaRadius < Q → L' < B.1)

include H hn hp hC hY hk

theorem on_physical_sheet (hd : M.DominantAbove C ∨ ∃ W U, Light.PhysicalAbove M X C W U) :
    ∃! B, Conclusion M X C p B := by
  obtain ⟨a,N,Y,ha,G,g,f⟩ := H.extend
  have h := G.above C ha
  have hc : N.DominantAbove C := by
    rcases hd with hd | ⟨W,U,hd⟩
    · exact g.dominant hd
    exact (hd.transfer g H.metric G.metric).dominant h ha
  let Q := f.falloff P
  let s := Q.solvesAbove p h hc ha
  let Z := Q.orders s.solves
  let B := Rest.momentum Z.m
  have ht : Strong.Measurements M X p B :=
    Locality.measurements g f (measured Q p h ha (g.normalized hn) hc s.solves)
  have hp' (x : Sph) : 0 ≤ Compact.graphPressure Y C (pt x) :=
    (hp x).trans_eq (f.graphPressure x)
  obtain ⟨hb,hl,he⟩ := smooth_explicit C Z s Q.differentiated hp' hC hY (f.conormal hk)
  refine ⟨B,⟨ht,hb,hl,he.trans (Locality.schwarzschild P.differentiated Q.differentiated
    f.agreement f.graphPressure).symm,?_⟩,fun b h => tendsto_nhds_unique h.1.1 ht.1⟩
  intro W U hw
  have hs := (hw.transfer g H.metric G.metric).source h ha Z s
  obtain ⟨hi,hm,ho⟩ := charged_explicit C Z s Q.differentiated hs hp' hC hY
    (f.conormal hk) Q.incoming
  exact ⟨hi,hm.trans (Locality.charged P.differentiated Q.differentiated f.agreement B W U
    f.graphPressure).symm,ho⟩

end OnGraph

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
