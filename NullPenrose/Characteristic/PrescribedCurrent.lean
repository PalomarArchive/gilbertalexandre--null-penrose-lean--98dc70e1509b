module

public import NullPenrose.Characteristic.PrescribedSegment
public import NullPenrose.ShearedComplete.MetricPressure

/-!
# Intrinsic data and their ambient extensions

An extension of the connection one-form may have a radial component
in ambient space. Both currents and the angular divergence depend only
on the one-form restricted to the closed characteristic sheet.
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

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

structure Prescription (C : Chart) (ν : ℝ) where
  W : Base → V3
  p : Base → ℝ
  e : Base → ℝ
  connection : ContDiff ℝ 1 W
  density : Continuous e
  matchW : EqOn C.M.torsion (fun z => tproj z.2 (W z)) (tube C.S.T)
  dominant : C.S.Dominant W e
  matchP : EqOn (C.data (C.S.convergence dominant)).p p (tube C.S.T)
  cross : C.S.Cross C.S.intrinsicGauss W e p ν
  initial : ∀ x ∈ S2, 0 ≤ p (0,x)

namespace Prescription

variable {C : Chart} {ν : ℝ} (R : Prescription C ν)

def projected (z : Base) := tproj z.2 (R.W z)

lemma projected_smooth : ContDiff ℝ 1 R.projected :=
  contDiff_tproj contDiff_snd R.connection

lemma radial_eq {z : Base} (hz : z ∈ tube C.S.T) :
    radial C.M.torsion z = tproj z.2 (radial R.W z) := by
  have h := tube_diff (C.torsion_C2.of_le (by norm_num)) R.projected_smooth
    C.S.time.continuous C.S.hT R.matchW hz (a := (1,0)) (by simp)
  refine h.trans ?_
  have hr := radial_deriv (R.projected_smooth.differentiable one_ne_zero z)
  have hw := (tangentMap z.2).hasFDerivAt.comp_hasDerivAt z.1
    (radial_deriv (R.connection.differentiable one_ne_zero z))
  rw [← tangentMap_apply]
  apply hr.unique
  exact hw.congr_of_eventuallyEq (Eventually.of_forall fun t => (tangentMap_apply _ _).symm)

lemma mixed (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    C.S.Jm C.M.torsion ω s = C.S.Jm R.W ω s := by
  have hz : (s,nVec ω.1 ω.2) ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  dsimp only [ScreenMetric.Jm]
  rw [R.radial_eq hz,R.matchW hz]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,project,tproj_dot_tan (Screen.tangent (axes_frame ω) i)]

lemma smoothJ : EqOn (C.S.smoothJ C.M.torsion) (C.S.smoothJ R.W) (tube C.S.T) := by
  intro z hz
  simp only [ScreenMetric.smoothJ,R.matchW hz,tproj,map_sub,map_smul,
    adj_normal hz.1,smul_zero,sub_zero]

lemma current {z : Base} (hz : z ∈ tube C.S.T) : C.S.rawJ C.M.torsion z = C.S.rawJ R.W z := by
  rw [← (C.S.smoothJ_near _ hz).eq_of_nhds,← (C.S.smoothJ_near _ hz).eq_of_nhds]
  exact R.smoothJ hz

lemma square {z : Base} (hz : z ∈ tube C.S.T) :
    C.S.rawJ C.M.torsion z ⬝ᵥ C.M.torsion z = C.S.rawJ R.W z ⬝ᵥ R.W z := by
  have ht : C.S.rawJ R.W z ⬝ᵥ z.2 = 0 := by
    rw [ScreenMetric.rawJ,smul_dotProduct,adj_tangent hz.1,smul_eq_mul,mul_zero]
  rw [R.current hz,R.matchW hz,dotProduct_comm,tproj_dot_tan ht,dotProduct_comm]

lemma divergence (s θ φ : ℝ) (hs : s ∈ Icc 0 (C.S.T (nVec θ φ))) :
    jdiv (C.S.rawJ C.M.torsion) s θ φ = jdiv (C.S.rawJ R.W) s θ φ := by
  have hz : (s,nVec θ φ) ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have hd (a : Base) := tube_diff (a := a) (C.S.smoothJ_C1 _ (C.torsion_C2.of_le (by norm_num)))
    (C.S.smoothJ_C1 _ R.connection) C.S.time.continuous C.S.hT R.smoothJ hz
  rw [jdiv,jdiv,← (C.S.smoothJ_near _ hz).fderiv_eq,← (C.S.smoothJ_near _ hz).fderiv_eq,
    hd (a := (0,eθ θ φ)) (frameS θ φ).hux,hd (a := (0,eφ θ φ)) (frameS θ φ).hvx]

end Prescription

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
