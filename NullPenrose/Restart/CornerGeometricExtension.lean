module

public import NullPenrose.Restart.CornerCollar

/-!
# Geometric crossing from extended transverse characteristic data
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

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

open Crossing (strip collar KnownSide ConsistentStrip TwoSided)
open scoped Matrix.Norms.Operator

variable {a b d : ℝ} {S : Sources}
    {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {W : Bool → Set Slice} {f g : Bool → Slice → Value} {p : Spacetime}

variable {K : Set Plane}

/-- The entire open collar carries a smooth Lorentzian solution, compatible
in the two stereographic charts. All derivatives along the common
characteristic hypersurface agree with the known side. -/
theorem cross_with_extension (L : LegPatch 1 0 O D G A)
    (hn : Natural 1 0 O G A) (hp : ScreenPositive 1 0 O D G)
    (ht : ∀ i, ∀ p ∈ LegStrip 1 0 O D, A i p 0 = 0)
    (hin : GaugeExtension.Incoming G A a O D)
    (hE : ∀ i, ∀ p ∈ GaugeExtension.box (Icc a 0) O D,
      Lorentzian (G i p) ∧ EinsteinMaxwellAt (G i) (exterior (A i)) ν p)
    (hK : K ⊆ D) (hr : Continuation.Strip ν P K H T)
    (he : DataEquations 0 1 ν P K H T) (hm : Continuation.Agrees P K G A H T)
    (hv : 0 < V') (hv' : V' < V) (ho : Icc 0 V ⊆ O) :
    ∃ b ∈ Ioo a 0, ∃ d > 0, ∃ w, Collared L ν b d V' w := by
  obtain ⟨b,hb,d,hd,S,w,hw⟩ := cross_extension L hn hp ht hin hE hK hr he hm hv hv' ho
  exact ⟨b,hb,d,hd,_,collared hw hin hb.1.le hb.2 hd ((Icc_subset_Icc_right hv'.le).trans ho)⟩

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
