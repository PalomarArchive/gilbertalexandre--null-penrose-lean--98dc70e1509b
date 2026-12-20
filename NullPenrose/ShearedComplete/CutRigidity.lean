module

public import NullPenrose.ShearedComplete.CutExtension
public import NullPenrose.ShearedComplete.RadiationRigidity
public import NullPenrose.Characteristic.RoundDivergence

/-!
# Charged equality without angular falloff of the Maxwell field

Sharp data have the measured profile on every generator. This implies
weighted regularity of their physical tangent representative. Hence
one can fit the original field and apply the exact charged squares.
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


namespace Radiation

variable {A : Radiation} {S : D3Smooth} {Q : ℝ}

lemma physical_current (A : Radiation) (s : ℝ) {x : V3} (hx : x ∈ S2) :
    A.physical.displacement s x = A.displacement s x := by
  simp [displacement,Maxwell.current,A.physical_star s hx,tproj]

lemma smooth_displacement (h : ContDiff ℝ 2 A.star) (s : ℝ) :
    ContDiff ℝ 1 (A.displacement s) :=
  (crossBL.isBoundedBilinearMap.contDiff.comp
    ((h.comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_id)).of_le (by norm_num)

lemma FluxData.closed_physical (h : A.FluxData S) : A.physical.Closed S.toComplete := by
  refine ⟨h.transport.initial,h.transport.ray,?_⟩
  intro ω t ht
  have hd := divS_congr_S2 (smooth_displacement (physical_smooth h.smooth) t)
    (smooth_displacement h.smooth t)
      (fun _ _ => A.physical_current t (nVec_dot_self _ _)) ω.1 ω.2
  change HasDerivAt _ (divS (A.physical.displacement t) ω.1 ω.2) t
  rw [hd]
  exact h.transport.derivative ω t ht

lemma physical_cone (ω : Angle) (s : ℝ) (h : A.Cone S.toComplete ω s) :
    A.physical.Cone S.toComplete ω s := by
  rw [Cone,physical_star _ _ (show sky ω ∈ S2 from nVec_dot_self _ _)]
  erw [project_tangent (axes_frame ω)]
  exact h

lemma FluxData.physical_laws (h : A.FluxData S) (hr : A.physical.Regular)
    (hq : Q = A.netCharge S.toComplete) {θ : Voltage} (Z : Test θ) :
    A.physical.Laws S.toComplete Z Q := by
  subst Q
  exact h.closed_physical.laws Z hr (fun ω s hs hn => physical_cone ω s (h.cone ω s hs hn))

lemma ContinuousData.physical (h : A.ContinuousData S) : A.physical.ContinuousData S :=
  ⟨h.connection,h.null,h.energy,h.mixed,h.first,h.electric,h.magnetic⟩


namespace FluxData

open NullPenrose.ChargedPenrose

variable (h : A.FluxData S) (hl : S.toComplete.Laws)
    (hp : S.toComplete.InitialPressure) (hc : A.ContinuousData S)
    (hQ : 0 ≤ Q) (hq : Q = A.netCharge S.toComplete)

include h hl hp hQ hq

lemma regular_of_eq (he : S.toComplete.energy = mCharged 0 Q S.toComplete.area) :
    A.physical.Regular := by
  subst Q
  obtain ⟨θ,hθ⟩ := optimized hQ (Complete.area_pos (S := S.toComplete) S.layered.cancellation)
  rw [← he] at hθ
  obtain ⟨a,ha⟩ := Cut.profile_of_sharp h hl hp (θ := θ) hθ
  exact physical_regular ha h.smooth

include hc

theorem charged_rigidity :
    S.toComplete.energy = mCharged 0 Q S.toComplete.area ↔
      ∃ (hr : A.physical.Regular) (θ : Voltage) (Z : Test θ),
        A.physical.ExteriorData S.toComplete hr Z := by
  constructor
  · intro he
    have hr := h.regular_of_eq hl hp hQ hq he
    obtain ⟨θ,Z,hZ⟩ :=
      (A.physical.charged_rigidity S hr hl hp hc.physical hQ hq (h.physical_laws hr hq)).mp he
    exact ⟨hr,θ,Z,hZ⟩
  rintro ⟨hr,θ,Z,hZ⟩
  exact (A.physical.charged_rigidity S hr hl hp hc.physical hQ hq
    (h.physical_laws hr hq)).mpr ⟨θ,Z,hZ⟩

omit hQ in
theorem overcharged (ho : S.toComplete.area < Q) :
    mCharged 0 Q S.toComplete.area < S.toComplete.energy := by
  have ha := Complete.area_pos (S := S.toComplete) S.layered.cancellation
  have hQ := ha.le.trans ho.le
  refine lt_of_le_of_ne (h.charged_bound hl hp hq hQ) ?_
  intro he
  have hr := h.regular_of_eq hl hp hQ hq he.symm
  exact he.not_lt (A.physical.overcharged S hr hl hp hc.physical hq (h.physical_laws hr hq) ho)

end FluxData

end Radiation

end RN


end

end NullPenrose.ShearedFit
