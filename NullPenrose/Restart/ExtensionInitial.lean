module

public import NullPenrose.Restart.ExtensionStrip

/-!
# Unconstrained data for a short characteristic leg from a single sphere
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg
open TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
variable {G H J : MetricFamily} {A T W : PotentialFamily}
variable {p : Coord} {i j : Bool}


/-- The null and affine gauge conditions are prescribed. The Einstein
and Maxwell equations along this leg will be solved from the cut. -/
structure Initial (ν : ℝ) (O : Set ℝ) (D : Set Plane) (G : MetricFamily)
    (A : PotentialFamily) : Prop where
  zero : 0 ∈ O
  patch : LegPatch 0 1 O D G A
  natural : Natural 0 1 O G A
  positive : ScreenPositive 0 1 O D G
  tangent : ∀ i, ∀ p ∈ LegStrip 0 1 O D, A i p 1 = 0

theorem Strip.initial (S : Strip ν O D G A) : Initial ν O D G A :=
  ⟨S.zero,S.patch,S.natural,S.positive,S.tangent⟩

namespace Initial
variable (S : Initial ν O D G A)
include S

theorem window : Window O D := ⟨S.patch.opened,S.zero,S.patch.window,S.patch.covers⟩

theorem frame (i : Bool) : ExtensionMomentum.Frame (G i) (strip O D) :=
  ⟨S.patch.metric i,S.patch.symmetric i,fun _ hp => S.patch.through hp,
    fun _ hp => hp.1,S.patch.block i,S.patch.affine i⟩

theorem restrict (w : Window I K) (hi : I ⊆ O) (hk : K ⊆ D) : Initial ν I K G A := by
  have h := strip_mono 0 1 hi hk
  exact ⟨w.zero,⟨S.patch.axes,w.opened,w.window,w.covers,S.patch.metric,S.patch.symmetric,
      S.patch.potential,fun i p hp => S.patch.block i p (h hp),
      fun i p hp => S.patch.affine i p (h hp)⟩,
    fun i j p h₁ h₀ ht => S.natural i j p h₁ h₀ (hi ht),
    fun i p hp => S.positive i p (h hp),fun i p hp => S.tangent i p (h hp)⟩

theorem toStrip (h : DataEquations 0 1 ν O D G A) : Strip ν O D G A :=
  ⟨S.zero,S.patch,S.natural,S.positive,S.tangent,fun i p hp => h i p (past_subset hp)⟩

end Initial

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
