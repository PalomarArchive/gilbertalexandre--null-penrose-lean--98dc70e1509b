module

public import NullPenrose.Uniformization.SachsSegmentEinstein

/-!
# Terminal sheets from a single spacetime cylinder

A given aligned uniformization yields a finite experiment on the restriction
of the original cylinder. Its incoming expansion and connection agree with
the observations in fixed luminosity coordinates.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Foliation

variable {D : Cylinder} {a r : ℝ} {X : Fields} {p : Ex} {L : D.Foliation a}
    (H : L.Represents X) (h : X.Solves p a)

namespace Represents

include H h

theorem terminal (hd : D.Dominant) : X.Terminal p (fun _ => D.areaRadius) := by
  let s := Sobolev.scale p
  intro K _
  filter_upwards [eventually_gt_atTop a] with r hr
  intro e hu hp _ ha
  have U := X.aligned_cut hu hp ha
  obtain ⟨G⟩ := U.inverse_exists
  let S := H.sky h hr U G
  let A := (H.segment h hr).admissible (H.energy h hr hd) S
  refine ⟨S.sheet A,(S.sheet_area A).trans (H.area h hr),?_,?_,?_⟩
  · intro x
    exact (S.sheet_radius A (label U x)).trans (H.radius_at h hr U G x)
  · intro x θ φ he
    exact (S.sheet_pressure A θ φ).trans (H.pressure_at h hr U G x θ φ he)
  intro x v hv
  rw [S.sheet_Z A (label U x)]
  exact H.connection_at h hr U G x v hv

theorem charged_segments {W V : EM.TwoForm} (hc : D.Charged W V) (hm : L.Matter X) :
    X.ChargedSegments p D.areaRadius (EM.initialCharge D.M W) := by
  let s := Sobolev.scale p
  intro K _
  filter_upwards [eventually_gt_atTop a] with r hr
  intro e hu hp _ ha
  have U := X.aligned_cut hu hp ha
  obtain ⟨G⟩ := U.inverse_exists
  exact ⟨H.segment h hr,H.sky h hr U G,W,V,H.source_free h hr hc,H.residual h hr hc,H.area h hr,
    rfl,H.radius_at h hr U G,H.pressure_at h hr U G,H.connection_at h hr U G,
    H.matter_at h hr U G hm⟩

end Represents

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
