module

public import NullPenrose.Uniformization.BondiAboveSmooth
public import NullPenrose.Uniformization.BondiAboveHodge
public import NullPenrose.Uniformization.BondiSpacetimeRigidity

/-!
# The smooth Bondi theorem on the graph domain

The two sharp inequalities and rest-sky equality criteria use
the same spacetime, the same luminosity foliation and the same
measured four-vector. Both the energy and residual conditions
are restricted to the part of the sheet above the initial cut.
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

open Luminosity NullPenrose.Potential.Schauder NullPenrose.ChargedPenrose
open scoped ContDiff
namespace OnGraph

variable {X : Luminosity.Fields} {M : Sachs.Metric} {a : ℝ} {C : Cut}
  (P : Falloff X) (p : Ex) (H : M.RestrictionAbove X C a) (ha : ∀ x : Sph, a < C.radius (pt x))
  (hn : M.profiles.Normalized) (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))
  {W U : EM.TwoForm}

include H ha hn

theorem measured (hd : M.DominantAbove C) {b : ℝ} (s : X.Solves p b) :
    Strong.Measurements M X p (Rest.momentum (P.mass s)) := by
  obtain ⟨t,G,g⟩ := H.far_solution hd ha (P.energy p a)
  rw [tendsto_nhds_unique (P.normalized s) (P.normalized g)]
  exact Strong.measurements P G p hn g

include hp

theorem schwarzschild (hd : M.DominantAbove C) :
    let s := P.solvesAbove p H hd ha
    let Y := P.orders s.solves
    let B := Rest.momentum Y.m
    let L := sqrt (‖B.2‖^2 + (C.areaRadius/2)^2)
    Strong.Measurements M X p B ∧ ‖B.2‖ < B.1 ∧ L ≤ B.1 ∧
      (B.1 = L ↔ ∃ O : Observer, (action O B).2 = 0 ∧
        ∃ (Z : Test uncharged) (ψ : V3 → ℝ),
          Exterior.Schwarzschild (data C O Y s P.differentiated).toComplete Z ψ) := by
  let s := P.solvesAbove p H hd ha
  exact ⟨measured P p H ha hn hd s.solves, uncharged_bondi C (P.orders s.solves) s
    P.differentiated hp⟩

theorem reissner_nordstrom (h : Light.PhysicalAbove M X C W U) :
    let s := P.solvesAbove p H (h.dominant H ha) ha
    let Y := P.orders s.solves
    let B := Rest.momentum Y.m
    let Q := Light.total C W U
    let L := sqrt (‖B.2‖^2 + (mCharged 0 Q C.areaRadius)^2)
    Strong.Measurements M X p B ∧ ‖B.2‖ < B.1 ∧ L ≤ B.1 ∧
      (B.1 = L ↔ Recovered C Y s P.differentiated W U) ∧
      (C.areaRadius < Q → L < B.1) := by
  let hd := h.dominant H ha
  let s := P.solvesAbove p H hd ha
  exact ⟨measured P p H ha hn hd s.solves, charged_bondi C (P.orders s.solves) s
    P.differentiated P.incoming (h.source H ha _ s) hp⟩

variable (hC : ContDiff ℝ ∞ C.radius) (hY : ContDiff ℝ ∞ P.leading) (hk : Conormal X)
include hC hY hk

theorem smooth_uncharged (hd : M.DominantAbove C) :
    let s := P.solvesAbove p H hd ha
    let Y := P.orders s.solves
    let B := Rest.momentum Y.m
    let L := sqrt (‖B.2‖^2 + (C.areaRadius/2)^2)
    Strong.Measurements M X p B ∧ ‖B.2‖ < B.1 ∧ L ≤ B.1 ∧
      (B.1 = L ↔ SmoothRest C Y s P.differentiated) := by
  let s := P.solvesAbove p H hd ha
  exact ⟨measured P p H ha hn hd s.solves, smooth_schwarzschild C (P.orders s.solves) s
    P.differentiated hp hC hY hk⟩

theorem smooth_charged (h : Light.PhysicalAbove M X C W U) :
    let s := P.solvesAbove p H (h.dominant H ha) ha
    let Y := P.orders s.solves
    let B := Rest.momentum Y.m
    let Q := Light.total C W U
    let L := sqrt (‖B.2‖^2 + (mCharged 0 Q C.areaRadius)^2)
    Strong.Measurements M X p B ∧ ‖B.2‖ < B.1 ∧ L ≤ B.1 ∧
      (B.1 = L ↔ SmoothDyonic C Y s P.differentiated W U) ∧
      (C.areaRadius < Q → L < B.1) := by
  let hd := h.dominant H ha
  let s := P.solvesAbove p H hd ha
  exact ⟨measured P p H ha hn hd s.solves, smooth_reissner_nordstrom C (P.orders s.solves) s
    P.differentiated hp hC hY hk P.incoming (h.source H ha _ s)⟩

end OnGraph

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
