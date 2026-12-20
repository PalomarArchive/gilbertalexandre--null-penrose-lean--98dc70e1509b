module

public import NullPenrose.ShearedComplete.BandMeasurement
public import NullPenrose.Restart.ShortLegGlobal

/-!
# # Physical competitors for a finite-resolution electric observation

The angular cores cover the unit sphere. The coherent metric and potential
are defined in the two stereographic charts, with an open collar containing
both variable endpoint cuts. All optical and electromagnetic measurements
on that cylinder are tied to derivatives in the same charts.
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

namespace Band

variable {ν Q E R : ℝ} {N : ℕ} (B : Band ν)

/-- All non-Maxwell source components that occur in the constraints vanish. -/
def Pure : Prop :=
  ∀ w : RN.Angle, ∀ s ∈ Icc 0 (B.S.T (RN.sky w)),
  let z := (s,RN.sky w)
  let T := project (axes w) (B.D.t z)
  let U := project (axes w) (B.S.starTrace B.D z)
  B.S.Jm B.W w s = (2:ℝ) • (B.D.p z • T - B.D.b z • U) ∧
    B.S.j w s = (inverse (skyBlock B.S.q w s) *ᵥ T) ⬝ᵥ T ∧
    B.e z = B.D.p z ^ 2 + B.D.b z ^ 2

/-- Open slab in the two null coordinates. -/
def slab (l b d : ℝ) (q : Slice) := q.1 ∈ Ioo (-d) d ∧ q.2.1 ∈ Ioo l b

/-- An actual spacetime realizing all the readings. Here V is the
coordinate of the terminal section and s starts at the initial cut. -/
structure Carrier (R V l b d : ℝ) (U : Bool → Slice → Einstein.Value) : Prop where
  width : 0 < d
  lower : ∀ w : RN.Angle, l < V - B.S.T (RN.sky w)
  upper : V < b
  coherent : Global.Coherent U
  regular : ∀ i q, slab l b d q →
    ContDiffAt ℝ 2 (U i) q ∧ Lorentzian (Einstein.metric (U i) (toChart q))
  measured : ∀ w : RN.Angle, ∀ s ∈ Icc 0 (B.S.T (RN.sky w)), ∀ i p,
    pointAt i p (V + s - B.S.T (RN.sky w)) (RN.sky w) →
    (fromChart p).2.2 ∈ cover.common i i →
    B.Measured w s i p (Einstein.metric (U i)) (Einstein.potential (U i))
  terminal : ∀ w : RN.Angle, ∀ i p, pointAt i p V (RN.sky w) →
    (fromChart p).2.2 ∈ cover.common i i →
    B.Terminal R w p (Einstein.metric (U i)) (Einstein.potential (U i))

/-- The smooth Einstein–Maxwell equations hold throughout the open collar. -/
def Electrovacuum (l b d : ℝ) (U : Bool → Slice → Einstein.Value) : Prop :=
  B.Pure ∧ ∀ i q, slab l b d q →
    ContDiffAt ℝ ∞ (U i) q ∧ Global.Physical ν (U i) q

namespace Carrier

variable {B : Band ν} {V l b d : ℝ} {U : Bool → Slice → Einstein.Value}
    (H : B.Carrier R V l b d U)

include H

theorem full_sky (w : RN.Angle) {s : ℝ} (hs : s ∈ Icc 0 (B.S.T (RN.sky w))) :
    ∃ i p, pointAt i p (V + s - B.S.T (RN.sky w)) (RN.sky w) ∧
      slab l b d (fromChart p) ∧
      B.Measured w s i p (Einstein.metric (U i)) (Einstein.potential (U i)) ∧
      (s = B.S.T (RN.sky w) →
        B.Terminal R w p (Einstein.metric (U i)) (Einstein.potential (U i))) := by
  obtain ⟨i,p,hv,hu,hx,_,hc⟩ := LongLeg.Data.angular_cover (RN.sky w) (nVec_unit _ _)
    (V + s - B.S.T (RN.sky w))
  have h : pointAt i p (V + s - B.S.T (RN.sky w)) (RN.sky w) := ⟨hv,hu,hx⟩
  refine ⟨i,p,h,?_,H.measured w s hs i p h hc,fun ht => H.terminal w i p ?_ hc⟩
  · change p 1 ∈ Ioo (-d) d ∧ p 0 ∈ Ioo l b
    rw [hu,hv]
    exact ⟨⟨neg_lt_zero.mpr H.width,H.width⟩,
      by constructor <;> linarith [hs.1,hs.2,H.lower w,H.upper]⟩
  rwa [ht,add_sub_cancel_right] at h

end Carrier

end Band

/-- All radii attainable by the optical measurements and the moment data.
The switches additionally impose initial marginality and a smooth vacuum
Einstein–Maxwell neighborhood. -/
def physical (ν Q E R : ℝ) (N : ℕ) (initialZero vacuum : Bool) : Set ℝ :=
  {r | ∃ B : Band ν, B.S.aC = r ∧ B.Readout Q E R N ∧
    (initialZero = true → ∀ x ∈ S2, B.p (0,x) = 0) ∧
    ∃ V l b d U, B.Carrier R V l b d U ∧ (vacuum = true → B.Electrovacuum l b d U)}

theorem physical_strict {ν Q E R r : ℝ} {N : ℕ} {z v : Bool}
    (hν : 0 ≤ ν) (hQ : 0 < Q) (hR : 0 < R)
    (hr : r ∈ physical ν Q E R N z v) : r + ν*r^3 < E := by
  obtain ⟨B,rfl,hB,_⟩ := hr
  exact B.strict hB hν hQ hR

namespace Lens

variable (A : Lens)

lemma pure : A.band.Pure := by
  intro w s hs
  dsimp only [band]
  rw [A.current w hs.1,A.focus w hs.1]
  simp [fieldData,Momentum.project]
  funext k
  simp [Momentum.project]

lemma inner_level :
    ∃ l : ℝ, 0 < l ∧ (∀ w : RN.Angle, l < A.V - A.S.T (RN.sky w)) ∧ l < A.V := by
  obtain ⟨x,hx,hm⟩ := isCompact_S2.exists_isMinOn
    ⟨_,show nVec 0 0 ∈ S2 from nVec_unit _ _⟩ A.smooth.continuous.continuousOn
  have h : A.leg.r₀ < A.u x := (A.inside_at hx).1
  refine ⟨(A.u x - A.leg.r₀)/2,half_pos (sub_pos.mpr h),?_,?_⟩
  · intro w
    change _ < A.R - A.leg.r₀ - (A.R - A.u (RN.sky w))
    have he : A.u x ≤ A.u (RN.sky w) := hm (show RN.sky w ∈ S2 from nVec_unit _ _)
    linarith
  unfold V
  linarith [(A.inside_at hx).2]

end Lens

end Resolution


end

end NullPenrose.ShearedFit
