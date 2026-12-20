module

public import NullPenrose.ShearedComplete.MetricGraph
public import NullPenrose.ShearedComplete.IntrinsicGauss

/-!
# The observed finite mass aspect of a screen metric

The level pressure, graph pressure, graph curvature and graph torsion
enter this formula through their original physical values only.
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


namespace ScreenMetric

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))

/-- Transverse expansion of the terminal graph in terms of the expansion
of the affine levels and the actual graph function. -/
def rawPg (W : Base → V3) (p : Base → ℝ) (θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  let Y := (S.T x,x)
  let k := tgrad S.T x
  p Y + (lapS S.T θ φ + 2 * (k ⬝ᵥ W Y) - k ⬝ᵥ k / S.R x) / S.R x ^ 2

/-- Twice the mass aspect of the graph, directly from the screen metric,
connection and fixed-level expansion. -/
def rawMeasured (W : Base → V3) (p : Base → ℝ) (ν θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  let r := S.R x
  r ^ 3 * S.rawKg θ φ + r ^ 2 * S.rawPg W p θ φ +
    r * divS (S.rawZ W) θ φ + r * (S.rawZ W x ⬝ᵥ S.rawZ W x) / 3 + ν * r ^ 3

variable (K : ℝ → ℝ → ℝ → ℝ) (ν : ℝ)
    (hK : ∀ s θ φ, s ∈ Ioo 0 (S.T (nVec θ φ)) →
      K s θ φ = (S.coframe (S.convergence hd)).polar.fittedOptics.gauss s θ φ)
    (hc : S.Cross K W e p ν)

include hK hc

lemma graph_pressure (θ φ : ℝ) :
    (S.induced W e p hW he hp hd hp₀).fitted.pg ν θ φ = S.rawPg W p θ φ := by
  let x := nVec θ φ
  let G := (S.induced W e p hW he hp hd hp₀).fitted
  have hr := S.hR x (nVec_dot_self θ φ)
  have hP : G.levelP ν (G.T x) θ φ = p (S.T x,x) :=
    S.pressure_eq W e p hW he hp hd hp₀ K ν hK hc (θ,φ)
      ⟨(S.hT x (nVec_dot_self θ φ)).le,le_rfl⟩
  dsimp only [FittedMomentumCone.pg, FittedMomentumCone.wk,rawPg]
  rw [hP,S.induced_size]
  change p (S.T x,x) + (lapS S.T θ φ + 2 * S.R x ^ 2 *
    ((tgrad S.T x ⬝ᵥ W (S.T x,x)) / S.R x ^ 2) -
    tgrad S.T x ⬝ᵥ tgrad S.T x / S.R x) / S.R x ^ 2 = _
  rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]

theorem measured_eq :
    (S.induced W e p hW he hp hd hp₀).fitted.measured ν = S.rawMeasured W p ν := by
  funext θ φ
  have hZ : (S.induced W e p hW he hp hd hp₀).fitted.Z (nVec θ φ) = S.rawZ W (nVec θ φ) :=
    S.graph_connection W e p hW he hp hd hp₀ (θ,φ)
  dsimp only [FittedMomentumCone.measured,rawMeasured]
  rw [S.induced_size,S.graph_curvature,S.graph_pressure W e p hW he hp hd hp₀ K ν hK hc,
    S.graph_divergence,hZ]

omit hK hc in
theorem intrinsic_measured (hc : S.Cross S.intrinsicGauss W e p ν) :
    (S.induced W e p hW he hp hd hp₀).fitted.measured ν = S.rawMeasured W p ν :=
  S.measured_eq W e p hW he hp hd hp₀ _ ν (S.intrinsicGauss_eq (S.convergence hd)) hc

omit hK hc in
theorem intrinsic_pressure (hc : S.Cross S.intrinsicGauss W e p ν) (ω : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (S.induced W e p hW he hp hd hp₀).fitted.levelP ν s ω.1 ω.2 = p (s,nVec ω.1 ω.2) :=
  S.pressure_eq W e p hW he hp hd hp₀ _ ν (S.intrinsicGauss_eq (S.convergence hd)) hc ω hs

end ScreenMetric


end

end NullPenrose.ShearedFit
