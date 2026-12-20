module

public import NullPenrose.ShearedComplete.RadiationTrace

/-!
# Removing artificial cut times from the first optical jet
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace Beam

variable (N : Beam) {s : ℝ}

/-- For a continuous derivative representative, finite exceptional times
are removable by the fundamental theorem of calculus. -/
lemma extend_derivative {f d : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hd : ContinuousOn d (Ioi 0))
    (hh : ∀ t > 0, t ∉ N.X.cuts → HasDerivAt f (d t) t) (hs : 0 < s) :
    HasDerivAt f (d s) s := by
  have hc (x) (hx : x ∈ Ioi (0:ℝ)) : ContinuousAt d x :=
    (hd x hx).continuousAt (Ioi_mem_nhds hx)
  have he : HasDerivAt (fun u => ∫ t in s..u, d t) (d s) s :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc s hs) (hc _ hs)
  refine (he.add_const (f s)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with u hu
  have hl : 0 < min s u := lt_min hs hu
  have hm : uIcc s u ⊆ Ioi 0 := fun _ ht => hl.trans_le ht.1
  have hI : IntervalIntegrable d MeasureTheory.volume s u :=
    (hd.mono hm).intervalIntegrable
  have hi := integral_eq_of_hasDerivAt_off_countable f d N.X.finite.countable
    (hf.mono (hm.trans Ioi_subset_Ici_self)) (fun t ht => hh t (hl.trans ht.1.1) ht.2) hI
  rw [hi,sub_add_cancel]


theorem polar_jet (hD : ∀ i j, ContinuousOn (fun s => N.Dm s i j) (Ioi 0))
    (hs : 0 < s) :
    (N.A s).IsSymm ∧ ∀ i j, HasDerivAt (fun t => N.M t i j) (N.Dm s i j) s := by
  have hc := N.A_cont Ioi_subset_Ici_self hD
  refine ⟨Matrix.IsSymm.ext fun i j => ?_,fun i j =>
    N.extend_derivative (N.M_cont i j) (hD i j)
      (fun _ ht hn => N.M_diff ht hn i j) hs⟩
  exact Measure.eqOn_open_of_ae_eq (N.domain_ae.mono fun t ht =>
    show N.A t j i = N.A t i j from congrArg (fun m : M2 => m i j)
      (N.A_symm ht.1 ht.2)) isOpen_Ioi (hc j i) (hc i j) hs

end Beam

end RN


end

end NullPenrose.ShearedFit
