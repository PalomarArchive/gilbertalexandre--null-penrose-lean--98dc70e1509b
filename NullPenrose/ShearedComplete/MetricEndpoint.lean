module

public import NullPenrose.ShearedComplete.MetricCross
public import NullPenrose.Characteristic.SkyEndpoint

/-!
# Terminal shape and the connection of a finite moving graph

The radial derivative of the physical metric supplies the complete
terminal shape, including the trace-free part of the inner velocity.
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


lemma inverse_scalar (r : ℝ) (hr : r ≠ 0) :
    inverse (r • (1 : M2)) = (1/r) • (1 : M2) := by
  have he : (r • (1 : M2)).det = r * r := by simp [sq]
  rw [inverse,adj_scalar,he,smul_smul,one_div,_root_.mul_inv_rev,_root_.mul_assoc,inv_mul_cancel₀ hr,mul_one]

namespace ScreenMetric

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))

def rawZ (x : V3) : V3 :=
  let Y := (S.T x,x)
  let k := tgrad S.T x
  tproj x (W Y) - (1/(2*S.R x ^ 2)) • tproj x (dual (radial S.q Y) k) +
    (1/S.R x) • tgrad S.R x

lemma rawZ_tan {x : V3} (hx : x ∈ S2) : S.rawZ W x ⬝ᵥ x = 0 := by
  simp only [rawZ,add_dotProduct,sub_dotProduct,smul_dotProduct,tproj_tangent hx,
    tgrad_tan _ x hx,smul_zero,sub_zero,add_zero]

lemma graph_shape (ω : ℝ × ℝ) :
    let x := nVec ω.1 ω.2
    S.B ω (S.T x) = (1/(2*S.R x ^ 2)) • skyBlock (radial S.q) ω (S.T x) := by
  dsimp only
  have hr := S.hR _ (nVec_dot_self ω.1 ω.2)
  rw [B,metricShape,S.graph,inverse_scalar _ (pow_ne_zero _ hr.ne'),
    Matrix.smul_mul,Matrix.one_mul,smul_smul,div_mul_div_comm,one_mul]

lemma sum_eq (h : S.NullConvergence) :
    (fun y => (S.coframe h).polar.T y + (S.coframe h).polar.u y) = S.R := by
  funext y
  change S.T y + (S.R y - S.T y) = S.R y
  abel

lemma graph_size (h : S.NullConvergence) (θ φ : ℝ) :
    (S.coframe h).polar.fittedOptics.R (nVec θ φ) = S.R (nVec θ φ) :=
  ((S.coframe h).polar.fittedOptics.R_eq θ φ).trans (congrFun (S.sum_eq h) _)

lemma delay_gradient (h : S.NullConvergence) (x : V3) :
    tgrad S.R x = tgrad S.T x + tgrad (S.coframe h).polar.u x := by
  let G := (S.coframe h).polar.fittedOptics
  have he := congrFun (tgrad_add G.hT G.hu) x
  have hR : (fun y => G.T y + G.u y) = S.R := S.sum_eq h
  rw [hR] at he
  exact he

lemma terminal_covector (h : S.NullConvergence) (ω : ℝ × ℝ) {b : V3}
    (hb : b ⬝ᵥ nVec ω.1 ω.2 = 0) :
    let x := nVec ω.1 ω.2
    let G := (S.coframe h).polar
    (1/(2*S.R x ^ 2)) • project (axes ω) (dual (radial S.q (S.T x,x)) b) =
      (1/S.R x) • (project (axes ω) b + project (axes ω) (dual (G.D (S.T x) x) b)) := by
  dsimp only
  let x := nVec ω.1 ω.2
  let G := (S.coframe h).polar
  have F := axes_frame ω
  have he : project (axes ω) (dual (G.B (S.T x,x)) b) =
      (1/(G.T x+G.u x)) • (project (axes ω) b +
        project (axes ω) (dual (G.D (S.T x) x) b)) :=
    G.seam_b ω hb
  have hB : block (axes ω) (G.B (S.T x,x)) =
      (1/(2*S.R x ^ 2)) • block (axes ω) (radial S.q (S.T x,x)) :=
    (S.polar_mixed h ω ⟨(S.hT x F.hxx).le,le_rfl⟩).trans (S.graph_shape ω)
  have hr : G.T x + G.u x = S.R x := congrFun (S.sum_eq h) x
  rw [block_apply F _ hb,block_dual,hB,Matrix.transpose_smul,Matrix.smul_mulVec,
    hr,← block_dual,← block_apply F _ hb] at he
  exact he

lemma induced_size (θ φ : ℝ) :
    (S.induced W e p hW he hp hd hp₀).fitted.R (nVec θ φ) = S.R (nVec θ φ) :=
  S.graph_size (S.convergence hd) θ φ

theorem graph_connection (ω : ℝ × ℝ) :
    (S.induced W e p hW he hp hd hp₀).fitted.Z (nVec ω.1 ω.2) = S.rawZ W (nVec ω.1 ω.2) := by
  let P := S.induced W e p hW he hp hd hp₀
  let x := nVec ω.1 ω.2
  have F := axes_frame ω
  have hR : P.capRadius x = S.R x :=
    (P.cap_eq F.hxx).trans (congrFun (S.sum_eq (S.convergence hd)) x)
  have hc := S.terminal_covector (S.convergence hd) ω (tgrad_tan S.T x F.hxx)
  dsimp only at hc
  refine tangent_ext F (P.fitted.Z_tan F.hxx) (S.rawZ_tan W F.hxx) ?_
  rw [FittedMomentumCone.Z,S.induced_size]
  change project (axes ω) (tproj x (P.tail (P.T x) x) + (1/S.R x) • tgrad P.u x) = _
  rw [P.tail_at_graph,Physical.outerTrace,hR,project_add,project_tangent F,project_sub,
    project_smul,project_smul]
  dsimp only [rawZ]
  rw [project_add,project_sub,project_smul,project_smul,project_tangent F,project_tangent F,
    hc,S.delay_gradient (S.convergence hd),project_add]
  change project (axes ω) (W (S.T x,x)) -
    (1/S.R x) • project (axes ω) (dual (P.D (S.T x) x) (tgrad S.T x)) +
    (1/S.R x) • project (axes ω) (tgrad P.u x) =
    project (axes ω) (W (S.T x,x)) -
    (1/S.R x) • (project (axes ω) (tgrad S.T x) +
      project (axes ω) (dual (P.D (S.T x) x) (tgrad S.T x))) +
    (1/S.R x) • (project (axes ω) (tgrad S.T x) + project (axes ω) (tgrad P.u x))
  module

end ScreenMetric


end

end NullPenrose.ShearedFit
