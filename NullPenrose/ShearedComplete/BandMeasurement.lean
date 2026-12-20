module

public import NullPenrose.ShearedComplete.BandOptics
public import NullPenrose.Restart.ShortLegSphere

/-!
# # Characteristic and spacetime measurements of a charged cylinder

Coordinate 0 is affine on the generators and 1 is the incoming null
coordinate. The sky columns are the derivatives of the stereographic
chart. All first derivatives below are computed from the spacetime metric
and potential. Measurements are made in the orthogonal gauge at constant
affine level v. The initial boundary may be a variable graph.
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

def skyColumn (i : Bool) (p : Coord) (k : Index) : V3 :=
  (push (pole i) p (Pi.single k 1)).2.2

def pointAt (i : Bool) (p : Coord) (v : ℝ) (x : V3) : Prop :=
  p 0 = v ∧ p 1 = 0 ∧ (RN.RadialChart.chart (pole i) p).2.2 = x

namespace Band

variable {ν : ℝ} (B : Band ν)

/-- First jet in a chart, including both pullbacks of the Maxwell field.
The shift from constant v to the given constant s accounts for the
electric and area corrections. -/
structure Measured (w : RN.Angle) (s : ℝ) (i : Bool) (p : Coord)
    (g : Coord → Mat) (a : Coord → Coord) : Prop where
  frame : NullBlock 1 0 (g p)
  metric : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    g p k l = B.S.q (s,RN.sky w) (skyColumn i p k) ⬝ᵥ skyColumn i p l
  affine : pdM g p 1 0 0 = 0
  outgoing : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    pdM g p 0 k l = radial B.S.q (s,RN.sky w) (skyColumn i p k) ⬝ᵥ skyColumn i p l
  connection : ∀ k ∈ screen 1 0,
    pdM g p 1 0 k / 2 = B.torsion (s,RN.sky w) (skyColumn i p k)
  pressure : incoming 1 0 g p = B.trace w s
  radiation : ∀ k ∈ screen 1 0,
    exterior a p 0 k = B.D.t (s,RN.sky w) ⬝ᵥ skyColumn i p k
  electric :
    exterior a p 0 1 + B.D.t (s,RN.sky w) ⬝ᵥ B.raised (s,RN.sky w) = B.D.p (s,RN.sky w)
  magnetic :
    exterior a p 2 3 + (B.slope (RN.sky w) ⬝ᵥ skyColumn i p 2) * exterior a p 0 3 -
      (B.slope (RN.sky w) ⬝ᵥ skyColumn i p 3) * exterior a p 0 2 =
        B.S.rawVolume (s,RN.sky w) * σ (p 2) (p 3)^2 * B.D.b (s,RN.sky w)

/-- Readings on the final cut, including the entire two-form and
trace-free incoming and outgoing second fundamental forms. -/
structure Terminal (R : ℝ) (w : RN.Angle) (p : Coord)
    (g : Coord → Mat) (a : Coord → Coord) : Prop where
  round : g p = metricTable 0 (R^2 * σ (p 2) (p 3)^2)
  connection : ∀ k ∈ screen 1 0, pdM g p 1 0 k = 0
  outgoing : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    pdM g p 0 k l / 2 = 1 / R * g p k l
  incoming : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    pdM g p 1 k l / 2 = B.S.rawPg B.W B.p w.1 w.2 / 2 * g p k l
  field : exterior a p = (LongLeg.radiation (B.D.p (B.S.T (RN.sky w),RN.sky w)) 0 0).form

end Band


namespace Lens

variable (A : Lens)

/-- Use a lower corner strictly inside the initial cut and carry the
solution strictly past the final radius. -/
def leg : LongLeg.Data where
  r₀ := A.ρ / 2
  positive := half_pos A.hρ
  R := A.R
  ν := A.ν
  G := LongLeg.Angular.ofSphere A.G (fun _ _ => A.field.contDiffAt)
  M := LongLeg.Angular.ofSphere A.mass A.mass_smooth

def V := A.R - A.leg.r₀

lemma V_pos : 0 < A.V := sub_pos.mpr A.below

def level (w : RN.Angle) (s : ℝ) := A.V + s - A.S.T (RN.sky w)

lemma level_eq (w : RN.Angle) (s : ℝ) : A.level w s = s + A.u (RN.sky w) - A.leg.r₀ := by
  change A.R - A.leg.r₀ + s - (A.R - A.u (RN.sky w)) = _
  ring

lemma level_pos (w : RN.Angle) {s : ℝ} (hs : 0 ≤ s) : 0 < A.level w s := by
  rw [A.level_eq]
  exact sub_pos.mpr ((A.inside w.1 w.2).1.trans_le (le_add_of_nonneg_left hs))

lemma level_le (w : RN.Angle) {s : ℝ} (hs : s ≤ A.S.T (RN.sky w)) :
    A.level w s ≤ A.V := by dsimp [level]; linarith

variable {w : RN.Angle} {s : ℝ} {i : Bool} {p : Coord}
    (hs : 0 ≤ s) (hp : pointAt i p (A.level w s) (RN.sky w))

include hs hp in
lemma measured_radius : A.leg.r (p 0) = s + A.u (RN.sky w) := by
  rw [hp.1,A.leg.r_eq (A.leg.interval_contains _ ⟨(A.level_pos w hs).le,le_rfl⟩),A.level_eq]
  ring

include hs hp in
lemma measured_electric : A.leg.P i p = A.P (s,RN.sky w) := by
  rw [LongLeg.Data.P,A.measured_radius hs hp]
  change A.G (RN.RadialChart.chart (pole i) p).2.2 / _ = _
  rw [hp.2.2]
  have h := A.electric w hs
  rw [A.volume] at h
  exact (div_eq_iff (sq_pos_of_pos (add_pos_of_nonneg_of_pos hs
    (A.positive (show RN.sky w ∈ S2 from nVec_unit _ _)))).ne').mpr
      (h.symm.trans (mul_comm _ _))

include hs hp in
lemma measured_pressure : A.leg.trace i p = A.band.trace w s := by
  rw [LongLeg.Data.trace,LongLeg.Data.A,A.measured_radius hs hp,A.band_trace w hs]
  change -(1 - A.mass (RN.RadialChart.chart (pole i) p).2.2 / _ +
    A.G (RN.RadialChart.chart (pole i) p).2.2 ^ 2 / _ + A.ν * _) / _ = _
  rw [hp.2.2]

lemma terminal_pressure (w : RN.Angle) :
    A.band.trace w (A.S.T (RN.sky w)) = A.S.rawPg A.W A.pressure w.1 w.2 := by
  have hx : RN.sky w ∈ S2 := nVec_unit _ _
  rw [A.band_trace w (A.S.hT _ hx).le]
  dsimp only [ScreenMetric.rawPg,RN.sky] at hx ⊢
  rw [A.pressure_value hx (A.S.hT _ hx).le,A.terminal,A.at_end,A.slope,
    A.lap_time,lapS_div A.hu,divS_eq_divA]
  unfold mass intensity
  simp only [neg_dotProduct,dotProduct_neg,dotProduct_smul,smul_eq_mul]
  rw [show A.S.T (nVec w.1 w.2) = A.R - A.u (nVec w.1 w.2) from rfl,
    show A.S.R (nVec w.1 w.2) = A.R from rfl]
  have hr := A.R_pos
  have hu := A.positive hx
  field_simp
  ring

end Lens


namespace Reading

variable {D : LongLeg.Data} {i : Bool} {p : Coord} {g : Coord → Mat} {a : Coord → Coord}
    (h : D.E1 i g a p)

include h

lemma sphere (k : Index) (hk : k ∈ screen 1 0) (l : Index) (hl : l ∈ screen 1 0) :
    g p k l = D.r (p 0)^2 * (skyColumn i p k ⬝ᵥ skyColumn i p l) := by
  rw [h.metric,skyColumn,skyColumn,push_dot (pole_sq i)]
  rw [show screen 1 0 = {2,3} by decide] at hk hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk hl
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp [metricTable]

lemma frame (hp : p 1 = 0) : NullBlock 1 0 (g p) := by
  have h₀ := D.block i hp
  rw [LongLeg.Data.metric,D.height_eq i hp] at h₀
  rwa [h.metric]

lemma expansion (hp : p 1 = 0) : incoming 1 0 g p = D.trace i p := by
  unfold incoming RN.Pulse.Development.GaugeData.Leg.form
  rw [trace_congr (H := fun k l =>
    (-D.A i p / (2 * D.r (p 0))) * g p k l) h.incoming,
    RN.Pulse.Development.GaugeData.Leg.trace_smul 1 0 (g p) _ (fun k l => g p k l),
    (frame h hp).trace_metric, LongLeg.Data.trace]
  ring

end Reading


namespace Lens

variable (A : Lens) {w : RN.Angle} {s : ℝ} {i : Bool} {p : Coord}
    {g : Coord → Mat} {a : Coord → Coord}

theorem measured_jet (hs : 0 ≤ s) (hp : pointAt i p (A.level w s) (RN.sky w))
    (h : A.leg.E1 i g a p) : A.band.Measured w s i p g a where
  frame := Reading.frame h hp.2.1
  metric k hk l hl := by
    rw [Reading.sphere h k hk l hl,A.measured_radius hs hp]
    change _ = ((s + A.u (RN.sky w))^2 • skyColumn i p k) ⬝ᵥ skyColumn i p l
    rw [smul_dotProduct,smul_eq_mul]
  affine := h.affine
  outgoing k hk l hl := by
    have he := h.outgoing k hk l hl
    rw [Reading.sphere h k hk l hl,A.measured_radius hs hp] at he
    have hr := A.leg.r_pos (p 0)
    rw [A.measured_radius hs hp] at hr
    change _ = radial A.family.q _ _ ⬝ᵥ skyColumn i p l
    rw [A.family.radial_q]
    change _ = ((2*(s + A.u (RN.sky w))) • skyColumn i p k) ⬝ᵥ skyColumn i p l
    rw [smul_dotProduct,smul_eq_mul]
    field_simp at he
    linarith
  connection k hk := by
    rw [A.band_torsion (show RN.sky w ∈ S2 from nVec_unit _ _) hs,h.torsion k hk,zero_div]
  pressure := (Reading.expansion h hp.2.1).trans (A.measured_pressure hs hp)
  radiation k hk := by
    rw [h.field,show A.band.D.t = 0 from rfl]
    rw [show screen 1 0 = {2,3} by decide] at hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp [LongLeg.radiation,Companion.Data.Radiation.form]
  electric := by
    rw [h.field,A.measured_electric hs hp,show A.band.D.t = 0 from rfl]
    simp [LongLeg.radiation,Companion.Data.Radiation.form,band,fieldData]
  magnetic := by
    rw [h.field,show A.band.D.b = 0 from rfl]
    simp [LongLeg.radiation,Companion.Data.Radiation.form]

theorem terminal_jet (hp : pointAt i p A.V (RN.sky w)) (h : A.leg.E1 i g a p) :
    A.band.Terminal A.R w p g a := by
  have ht : 0 ≤ A.S.T (RN.sky w) := (A.S.hT _ (nVec_unit _ _)).le
  have hx : pointAt i p (A.level w (A.S.T (RN.sky w))) (RN.sky w) := by
    rwa [level,add_sub_cancel_right]
  have hr := A.measured_radius ht hx
  rw [A.terminal] at hr
  refine ⟨by rw [h.metric,hr], h.torsion, ?_, ?_, ?_⟩
  · intro k hk l hl
    rw [h.outgoing k hk l hl,hr]
  · intro k hk l hl
    have hu := (A.measured_pressure ht hx).trans (A.terminal_pressure w)
    change _ = A.S.rawPg A.W A.pressure w.1 w.2 / 2 * g p k l
    rw [h.incoming k hk l hl,← hu,LongLeg.Data.trace]
    ring
  have he (k : Index) : A.leg.η i p k = 0 := by
    simp [LongLeg.Data.η,hr,show A.leg.R = A.R from rfl]
  rw [h.field,A.measured_electric ht hx,he,he]
  rfl

end Lens

end Resolution


end

end NullPenrose.ShearedFit
