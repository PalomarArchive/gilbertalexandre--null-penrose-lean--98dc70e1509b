module

public import NullPenrose.Characteristic.SpinMeasure
public import NullPenrose.ShearedComplete.MetricRigidity

/-!
# The spacetime realization of a screen metric

Starting with the metric in a terminal sky, construct the parallel
coframe and a Lorentzian collar with a prescribed torsion and free
transverse shape. Identify the actual Einstein contractions with
metric derivatives, including the one-sided traces. This removes the
differential cross-focusing assumption for the induced observations.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

open Horizon FiniteInequality

namespace ScreenMetric

variable (S : ScreenMetric) (h : S.NullConvergence)
    (W : Base → V3) (P : Base → Endo) (hW : ContDiff ℝ 2 W) (hP : ContDiff ℝ 2 P)

/-- The source data for the four-dimensional extension. -/
def collar : Horizon.Data where
  toFiniteCoframe := S.coframe h
  W := W
  P := P
  hW := hW
  hP := hP

local notation "D" => S.collar h W P hW hP

lemma collar_screen (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (D).screenMatrix ω s = skyBlock S.q ω s :=
  ((D).screen_matrix ω s).trans (S.Q_metric ω hs)

lemma collar_area : (D).aC = S.aC := by
  unfold Horizon.Data.aC aC
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun ω =>
    congrArg (fun M : M2 => Real.sqrt M.det)
      (S.collar_screen h W P hW hP ω ⟨le_rfl,(S.hT _ (nVec_dot_self _ _)).le⟩)))

lemma collar_current (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    project (axes ω) (((D).incoming ν).mixedRicci (s,nVec ω.1 ω.2)) = S.Jm W ω s :=
  S.mixed_trace h W ((D).energy ν) (fun x => (D).p (0,x)) (hW.of_le (by norm_num))
    ((D).energy_cont ν) ((D).p_C2.continuous.comp (continuous_const.prodMk continuous_id)) ω hs

theorem collar_ricci (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    let z := (s,nVec ω.1 ω.2)
    let u := axes ω 0
    let v := axes ω 1
    (D).ricLL z u v = 2 * S.j ω s ∧
      ∀ i, (D).ricLA z u v (axes ω i) = S.Jm W ω s i := by
  have hz : (D).Tube (s,nVec ω.1 ω.2) := ⟨nVec_dot_self _ _,hs⟩
  have F := axes_frame ω
  constructor
  · exact ((D).ricLL_eq (z := (s,nVec ω.1 ω.2)) F).trans
      (congrArg (fun j => 2 * j) (S.polar_focus h ω hs))
  · intro i
    exact ((D).ricLA_eq 0 hz F (Screen.tangent F i)).trans
      (congrFun (S.collar_current h W P hW hP 0 ω hs) i)

lemma collar_dominant (ν : ℝ) : (D).Dominant ν ↔ S.Dominant W ((D).energy ν) := by
  rw [(D).dominant_iff]
  constructor
  · intro hd ω s hs
    have hh := hd ω s hs
    have hc := S.collar_current h W P hW hP ν ω hs
    refine ⟨h ω s hs, hh.1, ?_⟩
    rw [← S.Q_metric ω hs, Parallel.norm_sq (S.Q_positive ω hs).ne', ← hc, S.j_eq ω hs]
    exact hh.2
  · exact S.incoming_dominant h W ((D).energy ν) (fun x => (D).p (0,x)) (hW.of_le (by norm_num))
      ((D).energy_cont ν) ((D).p_C2.continuous.comp (continuous_const.prodMk continuous_id))

lemma collar_gauss (s θ φ : ℝ) (hs : s ∈ Ioo 0 (S.T (nVec θ φ))) :
    (D).intrinsic (s,nVec θ φ) = S.intrinsicGauss s θ φ := by
  rw [S.intrinsicGauss_eq h _ _ _ hs, Horizon.Data.intrinsic, skyDiv_polar]
  rfl

lemma collar_energy (ν s θ φ : ℝ) (hs : s ∈ Ioo 0 (S.T (nVec θ φ))) :
    let z := (s,nVec θ φ)
    (D).energy ν z =
      S.intrinsicGauss s θ φ + radial (D).p z + (D).theta z * (D).p z -
      jdiv (S.rawJ W) s θ φ / S.rawVolume z -
      S.rawJ W z ⬝ᵥ W z / S.rawVolume z + 3 * ν := by
  have hd := S.divergence_eq h W (hW.of_le (by norm_num)) (θ,φ) hs
  have hw := S.square_eq h W (θ,φ) (Ioo_subset_Icc_self hs)
  dsimp only
  rw [Horizon.Data.energy, S.collar_gauss h W P hW hP s θ φ hs, skyDiv_polar]
  erw [← hd, ← hw]
  rfl

theorem collar_cross (ν : ℝ) : S.Cross S.intrinsicGauss W ((D).energy ν) (D).p ν := by
  intro s θ φ hs
  let z := (s,nVec θ φ)
  have hq : (D).volume z = S.rawVolume z := S.q_volume h (θ,φ) (Ioo_subset_Icc_self hs)
  have hd := radial_deriv (((D).volume_C2.differentiable (by norm_num)) z)
  have hp := radial_deriv (((D).p_C2.differentiable (by norm_num)) z)
  have hv : HasDerivAt (fun t => S.rawVolume (t,nVec θ φ)) (radial (D).volume z) s :=
    hd.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hs)
      (fun _ ht => (S.q_volume h (θ,φ) (Ioo_subset_Icc_self ht)).symm))
  refine (hv.mul hp).congr_deriv ?_
  rw [(D).radial_volume (z := z) ⟨nVec_dot_self _ _,Ioo_subset_Icc_self hs⟩, hq]
  dsimp only [rawCross]
  rw [S.collar_energy h W P hW hP ν s θ φ hs]
  dsimp only [z]
  ring

variable {ν : ℝ} (ha : Horizon.Data.Admissible (S.collar h W P hW hP) ν)

include ha

theorem collar_measured : (D).measured ν = S.rawMeasured W (D).p ν := by
  have hd := (S.collar_dominant h W P hW hP ν).mp ha.dominant
  rw [← ha.measured_eq]
  exact S.intrinsic_measured W ((D).energy ν) (D).p (hW.of_le (by norm_num))
    ((D).energy_cont ν) (D).p_C2.continuous hd ha.expansion ν (S.collar_cross h W P hW hP ν)

theorem collar_penrose (hν : 0 ≤ ν) :
    Real.sqrt (‖(D).dipole ν‖ ^ 2 + mν ν S.aC ^ 2) ≤ (D).meanEnergy ν := by
  rw [← S.collar_area h W P hW hP]
  exact ha.penrose hν

theorem collar_rigidity (hν : 0 ≤ ν) :
    (D).meanEnergy ν = Real.sqrt (‖(D).dipole ν‖ ^ 2 + mν ν S.aC ^ 2) ↔
      ∃ O : Observer, (O.physical ha.physical).SchwarzschildData ν := by
  rw [← S.collar_area h W P hW hP]
  exact ha.rigidity hν

theorem collar_rest (hν : 0 ≤ ν) :
    (D).meanEnergy ν = Real.sqrt (‖(D).dipole ν‖ ^ 2 + mν ν S.aC ^ 2) ↔
      ∃ v : V3, ∃ t : ℝ, v ⬝ᵥ v = 1 ∧ S.RestFields W ((D).energy ν) (D).p ν v t := by
  have hd := (S.collar_dominant h W P hW hP ν).mp ha.dominant
  unfold Horizon.Data.meanEnergy Horizon.Data.dipole
  rw [S.collar_measured h W P hW hP ha]
  exact S.rest_iff W ((D).energy ν) (D).p (hW.of_le (by norm_num))
    ((D).energy_cont ν) (D).p_C2.continuous hd ha.expansion
    (S.collar_cross h W P hW hP ν) hν

end ScreenMetric

end

end NullPenrose.ShearedFit
