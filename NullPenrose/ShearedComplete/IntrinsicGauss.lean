module

public import NullPenrose.ShearedComplete.SpinComparison
public import NullPenrose.ShearedComplete.MetricFlux

/-!
# Computing the curvature term from the screen metric

Use the positive square root of the two-metric in the connection formula.
Only the metric and two of its angular derivatives occur. Agreement on a
neighbourhood of the sheet justifies both differentiations in the formula.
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


namespace ScreenMetric

variable (S : ScreenMetric)

/-- The adjugate of the positive square-root coframe, from the raw metric. -/
def rawAdj (z : Base) : Endo :=
  let r := S.rawVolume z
  let k := Real.sqrt (S.rawTr z + 2 * r)
  Tensor.adjugate z.2 ((1 / k) •
    tangentPart z.2 (S.q z + r • ContinuousLinearMap.id ℝ V3))

def rawFlux (z : Base) : V3 :=
  Screen.flux z.2 (S.rawAdj z) (S.rawVolume z) (Screen.columns S.rawAdj z)

/-- Curvature of the screen, in the square-root coframe of the level metric. -/
def intrinsicGauss (s θ φ : ℝ) : ℝ :=
  (1 - jdiv S.rawFlux s θ φ) / S.rawVolume (s,nVec θ φ)

lemma rawAdj_near {z : Base} (hz : z ∈ tube S.T) :
    S.rawAdj =ᶠ[𝓝 z] S.rootAdj := by
  filter_upwards [S.det_rep.choose_spec.2.2.2 z hz,
    S.trace_rep.choose_spec.2.2.2 z hz] with y hd ht
  unfold rootAdj root scale volume trace determinant rawAdj rawVolume
  simp only [hd,ht]

lemma rawFlux_near {z : Base} (hz : z ∈ tube S.T) :
    S.rawFlux =ᶠ[𝓝 z] S.rootFlux := by
  have ha := S.rawAdj_near hz
  filter_upwards [ha,ha.eventuallyEq_nhds,S.det_rep.choose_spec.2.2.2 z hz] with y hy hdy hd
  have hv : S.rawVolume y = S.volume y := congrArg Real.sqrt hd.symm
  unfold rawFlux rootFlux Screen.columns
  rw [hy,hv,hdy.fderiv_eq]

/-- Eliminates the propagated coframe, its initial rotation, and all positive
extensions from the curvature in the cross-focusing equation. -/
theorem intrinsicGauss_eq (h : S.NullConvergence) (s θ φ : ℝ)
    (hs : s ∈ Ioo 0 (S.T (nVec θ φ))) :
    S.intrinsicGauss s θ φ = (S.coframe h).polar.fittedOptics.gauss s θ φ := by
  have hc := Ioo_subset_Icc_self hs
  have hg := S.rawFlux_near (z := (s,nVec θ φ)) ⟨nVec_dot_self _ _,hc⟩
  change (1 - jdiv S.rawFlux s θ φ) / S.rawVolume (s,nVec θ φ) =
    (1 - jdiv (S.coframe h).polar.fittedOptics.H s θ φ) /
      (S.coframe h).polar.fittedOptics.q (s,nVec θ φ)
  rw [S.q_volume h (θ,φ) hc,S.polar_div h s θ φ ⟨hs.1.le,hs.2⟩]
  simp only [jdiv,hg.fderiv_eq]

end ScreenMetric
end
end NullPenrose.ShearedFit
