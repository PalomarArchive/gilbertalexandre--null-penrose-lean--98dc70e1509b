module

public import NullPenrose.ShearedComplete.BandNeighborhood
public import NullPenrose.Restart.ShortLegCollar

/-!
# # Realization of every smooth finite-resolution test cylinder

The same solution of the characteristic equations measures the full
cylinder, including vanishing transverse radiation at the terminal cut.
The lower and upper endpoints of the physical cylinder lie strictly
inside the interval of the Einstein–Maxwell solution.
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


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open ZonalCaps

namespace Resolution

open RN.Pulse.Development RN.RadialChart
open RN.Pulse.Development.GaugeData.Leg
open NullPenrose.Characteristic.Goursat NullPenrose.Characteristic.Goursat.Chart
open Stereo
open scoped ContDiff

namespace Lens

variable (A : Lens) {Q E : ℝ} {N : ℕ}

theorem carried {l b : ℝ} (hl : ∀ w : RN.Angle, l < A.V - A.S.T (RN.sky w)) (hb : A.V < b)
    (H : A.leg.TwoSided l b) :
    ∃ d U, A.band.Carrier A.R A.V l b d U ∧ A.band.Electrovacuum l b d U := by
  obtain ⟨d,hd,U,hc,hp,he⟩ := H
  refine ⟨d,U,⟨hd,hl,hb,hc,?_,?_,?_⟩,A.pure,fun i q hq => hp i q hq.1 hq.2⟩
  · intro i q hq
    have hm := hp i q hq.1 hq.2
    exact ⟨hm.1.of_le (by simp),hm.2.signature⟩
  · intro w s hs i p ht ht'
    have hv : p 0 ∈ Ioo l b := by
      rw [ht.1]
      change A.V + s - A.S.T (RN.sky w) ∈ Ioo l b
      have hu : s ≤ A.S.T (RN.sky w) := hs.2
      constructor <;> linarith [hl w,hs.1]
    exact A.measured_jet hs.1 ht (he i p ⟨ht.2.1,hv,ht'⟩)
  intro w i p ht ht'
  have hv : p 0 ∈ Ioo l b := by
    rw [ht.1]
    exact ⟨(hl w).trans (sub_lt_self _ (A.S.hT _ (nVec_unit _ _))),hb⟩
  exact A.terminal_jet ht (he i p ⟨ht.2.1,hv,ht'⟩)

theorem physically_attained (h : A.Samples Q E N)
    (H : ∀ l b : ℝ, 0 < l → l < b → A.leg.TwoSided l b) (z v : Bool) :
    √(smean fun x => A.u x ^ 2) ∈ physical A.ν Q E A.R N z v := by
  obtain ⟨l,hl,hlo,hv⟩ := A.inner_level
  obtain ⟨d,U,hc,he⟩ := A.carried hlo (lt_add_one A.V) (H _ _ hl (hv.trans (lt_add_one _)))
  exact ⟨A.band,A.area,A.band_readout h,fun _ x _ => A.initial x,A.V,l,A.V+1,d,U,hc,fun _ => he⟩

end Lens

end Resolution


end

end NullPenrose.ShearedFit
