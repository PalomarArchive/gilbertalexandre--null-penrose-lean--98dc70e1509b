module

public import NullPenrose.Uniformization.FGGaussianFrames

/-!
# The intrinsic affine sheet of a Gaussian source

The initial metric and its area density, normal connection, incoming
expansion and mixed stress are functions of the original spacetime metric.
Independence of the orthonormal frame lets the local formulas glue on the
whole sphere. The stress is extended by its initial value at negative
parameters solely for the global continuity statement.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace Source

variable (S : Source)

def angular (z : Base) :=
  induced horizontal ⟨horizontal_add,fun r v => horizontal_smul v r⟩ (S.M.g (atH z))

lemma angular_C6 : ContDiff ℝ 6 S.angular :=
  induced_smooth (fun _ => horizontal)
    (fun _ => ⟨horizontal_add,fun r v => horizontal_smul v r⟩)
    (fun _ => contDiff_const) (S.smooth.comp atH_smooth)

lemma angular_pair (z : Base) (u v : V3) :
    S.angular z v ⬝ᵥ u = S.M.g (atH z) (horizontal u) (horizontal v) := induced_pair ..

lemma metric_pos (x : Sph) {s : ℝ} (hs : 0 ≤ s) :
    0 < Rest.Geometry.gramDet x (S.angular (s,pt x)) := by
  obtain ⟨u,v,h⟩ := frame_at (pt_dot_self x)
  have hf : Frame (![u,v] 0) (![u,v] 1) (pt x) := h
  rw [Rest.Geometry.gramDet,det_block hf]
  refine (Affine.Sky.positive_block hf ?_).1
  intro v hv hn
  rw [S.angular_pair]
  exact S.spacelike (s,pt x) (pt_dot_self x) hs _ hv hn

private lemma fourthRoot {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hp : 0 < f 0) :
    DifferentiableAt ℝ (fun t => Real.sqrt (Real.sqrt (f t))) 0 :=
  ((hf.differentiable one_ne_zero 0).sqrt hp.ne').sqrt (Real.sqrt_pos.mpr hp).ne'

private lemma radial_smooth {Q : Base → Endo} (hQ : ContDiff ℝ 6 Q) (x : Sph) :
    ContDiff ℝ 1 (fun t : ℝ => Q (t,pt x)) :=
  (hQ.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)

private lemma gram_smooth {Y : ℝ → Endo} (hY : ContDiff ℝ 1 Y) (x : Sph) :
    ContDiff ℝ 1 (fun t : ℝ => Rest.Geometry.gramDet x (Y t)) :=
  Screen.det_smooth (x := fun _ => pt x) (A := fun t => tangentPart (pt x) (Y t))
    contDiff_const (smooth_tangentPart (x := fun _ => pt x) (A := Y) contDiff_const hY)

lemma radius_initial (x : Sph) :
    DifferentiableAt ℝ (fun t => Rest.Geometry.radius x (S.angular (t,pt x))) 0 := by
  exact fourthRoot (gram_smooth (radial_smooth S.angular_C6 x) x) (S.metric_pos x (s := 0) le_rfl)

lemma valid (p : Domain) : ∃ a : Event × Event,
    (Tetrad.standard a.1 a.2).Valid S.M (point p) := by
  obtain ⟨u,v,_,_,h⟩ := S.local_frame p
  exact ⟨(u p,v p),h.self_of_nhds⟩

def trace (p : Domain) : ℝ :=
  let u := (S.valid p).choose.1
  let v := (S.valid p).choose.2
  S.M.K (point p) u other u + S.M.K (point p) v other v

def density (ν : ℝ) (p : Domain) : ℝ :=
  let u := (S.valid p).choose.1
  let v := (S.valid p).choose.2
  (Tetrad.standard u v).einstein S.M ν (point p) ell other

lemma trace_eq {p : Domain} {u v : Event}
    (h : (Tetrad.standard u v).Valid S.M (point p)) :
    S.trace p = S.M.K (point p) u other u + S.M.K (point p) v other v :=
  Affine.expansion_eq h (S.valid p).choose_spec _

lemma density_eq (ν : ℝ) {p : Domain} {T : Tetrad} (h : T.Valid S.M (point p)) :
    S.density ν p = T.einstein S.M ν (point p) ell other := by
  dsimp only [density]
  rw [h.einstein_eq (S.valid p).choose_spec]

lemma trace_cont : Continuous S.trace := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨u,v,hu,hv,h⟩ := S.local_frame p
  have hc := (Local.K S.M point_cont.continuousAt hu (continuousAt_const (y := other)) hu).add
    (Local.K S.M point_cont.continuousAt hv (continuousAt_const (y := other)) hv)
  exact hc.congr (h.mono fun z hz => (S.trace_eq hz).symm)

lemma density_cont (ν : ℝ) : Continuous (S.density ν) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨u,v,hu,hv,h⟩ := S.local_frame p
  exact (Local.einstein S.M point_cont.continuousAt hu hv ν).congr
    (h.mono fun z hz => (S.density_eq ν hz).symm)

/-- The physical sheet is read from metric derivatives in the old
coordinates before any normalization. -/
def sheet (ν : ℝ) : Sheet where
  q x t := S.angular (t,pt x)
  regular := S.angular_C6.continuous.comp
    (continuous_snd.prodMk (continuous_pt.comp continuous_fst))
  initial := S.radius_initial
  w x := tproj (pt x) (S.M.torsion (0,pt x))
  p x := S.trace (x,0)
  e x t := S.density ν (x,t)
  w_cont := by
    have h := (S.M.torsion_smooth (S.smooth.of_le (by norm_num))).continuous.comp
      (continuous_const (y := (0:ℝ)) |>.prodMk continuous_pt)
    exact h.sub ((h.dotProduct continuous_pt).smul continuous_pt)
  p_cont := S.trace_cont.comp (continuous_id.prodMk continuous_const)
  e_cont := S.density_cont ν
  tangent x := tproj_tangent (pt_dot_self x) _

end Source
end GaussianEnd

end NullPenrose.Uniformization.FG
end
