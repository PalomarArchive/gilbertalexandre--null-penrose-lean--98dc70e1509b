module

public import NullPenrose.Restart.ExtensionSolve
public import NullPenrose.Restart.ExtensionFields
public import NullPenrose.Restart.ExtensionMomentumFrame

/-!
# The normalized transverse characteristic on a neighborhood of the cut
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


structure Strip (ν : ℝ) (O : Set ℝ) (D : Set Plane) (G : MetricFamily)
    (A : PotentialFamily) : Prop where
  zero : 0 ∈ O
  patch : LegPatch 0 1 O D G A
  natural : Natural 0 1 O G A
  positive : ScreenPositive 0 1 O D G
  tangent : ∀ i, ∀ p ∈ LegStrip 0 1 O D, A i p 1 = 0
  past : DataEquations 0 1 ν (O ∩ Iic 0) D G A

abbrev strip (O : Set ℝ) (D : Set Plane) := LegStrip 0 1 O D

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ} {G : MetricFamily} {A : PotentialFamily}

lemma past_mono (hi : I ⊆ O) (hk : K ⊆ D) :
    strip (I ∩ Iic 0) K ⊆ strip (O ∩ Iic 0) D :=
  fun _ hp => ⟨hp.1,⟨hi hp.2.1.1,hp.2.1.2⟩,hk hp.2.2⟩

lemma past_subset : strip (O ∩ Iic 0) D ⊆ strip O D :=
  fun _ hp => ⟨hp.1,hp.2.1.1,hp.2.2⟩

namespace Strip
variable (S : Strip ν O D G A)
include S

theorem window : Window O D := ⟨S.patch.opened,S.zero,S.patch.window,S.patch.covers⟩

theorem frame (i : Bool) : ExtensionMomentum.Frame (G i) (strip O D) :=
  ⟨S.patch.metric i,S.patch.symmetric i,fun _ hp => S.patch.through hp,
    fun _ hp => hp.1,S.patch.block i,S.patch.affine i⟩

theorem restrict (w : Window I K) (hi : I ⊆ O) (hk : K ⊆ D) : Strip ν I K G A := by
  have h := strip_mono 0 1 hi hk
  exact ⟨w.zero,⟨S.patch.axes,w.opened,w.window,w.covers,S.patch.metric,S.patch.symmetric,
      S.patch.potential,fun i p hp => S.patch.block i p (h hp),
      fun i p hp => S.patch.affine i p (h hp)⟩,
    fun i j p h₁ h₀ ht => S.natural i j p h₁ h₀ (hi ht),
    fun i p hp => S.positive i p (h hp),fun i p hp => S.tangent i p (h hp),
    fun i p hp => S.past i p (past_mono hi hk hp)⟩

end Strip

/-- The two smooth representatives coincide throughout the open known side,
including points off the axis. Consequently all coordinate jets match. -/
def Agrees (O : Set ℝ) (D : Set Plane) (G : MetricFamily) (A : PotentialFamily)
    (H : MetricFamily) (T : PotentialFamily) : Prop :=
  ∀ i (p : Coord), p 1 ∈ O → p 1 < 0 → angular p ∈ D → G i p = H i p ∧ A i p = T i p

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
