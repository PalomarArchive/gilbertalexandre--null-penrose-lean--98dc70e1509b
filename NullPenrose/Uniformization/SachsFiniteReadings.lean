module

public import NullPenrose.Characteristic.CutUniformized
public import NullPenrose.Characteristic.LorentzScreen

/-!
# Reading the finite affine sheet in spacetime

A single positive orthonormal pair gives the incoming expansion
and all three Einstein current components. The first cut area is
calculated in the original, unnormalized coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)

namespace Gaussian

namespace Chart

variable (C : Chart) {ν : ℝ} (H : C.Admissible ν)

theorem current (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    let h := H.dominant.convergence
    let z := (s,nVec ω.1 ω.2)
    let y := atH z
    ∃ u v, C.M.ScreenPair y u v ∧
      let i := horizontal u
      let j := horizontal v
      let T := C.M.einstein ν y i j ell
      (C.data h).p z = C.M.K y i other i + C.M.K y j other j ∧
      (C.data h).energy ν z = T other ∧
      2 * C.S.j ω s = T ell ∧ ∀ k, C.S.Jm C.M.torsion ω s k = T (horizontal (axes ω k)) := by
  let h := H.dominant.convergence
  let z := (s,nVec ω.1 ω.2)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have F : Frame (axes ω 0) (axes ω 1) z.2 := axes_frame ω
  have hv : C.M.ScreenPair (atH z) (C.I z (axes ω 0)) (C.I z (axes ω 1)) :=
    ⟨C.B_tan hz.1 _,C.B_tan hz.1 _,(C.orthogonal hz F.hux F.hux).trans F.hu,
      (C.orthogonal hz F.hux F.hvx).trans F.huv,(C.orthogonal hz F.hvx F.hvx).trans F.hv⟩
  refine ⟨_,_,hv,(C.expansion_eq h hz F).symm,?_,(C.null_stress ν ω hs).symm,fun k => ?_⟩
  · exact ((C.data h).energy_eq hz F ν).trans (C.stress_other h hz F ν).symm
  exact ((C.S.collar_ricci h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h) ω hs).2 k).symm.trans
      (C.stress_mixed h hz F ν (Screen.tangent F k)).symm

end Chart

namespace Affine

open NullPenrose.SphereGreenOperator (skyMeasure)
open NullPenrose.Uniformization.FG.Rest.Geometry (gramDet)

namespace Geometry

variable (G : Geometry)

def initialBlock (ω : ℝ × ℝ) : M2 :=
  Matrix.of fun i j => G.M.g (atH (0,nVec ω.1 ω.2))
    (horizontal (axes ω i)) (horizontal (axes ω j))

lemma initial_area (ω : ℝ × ℝ) :
    Real.sqrt (G.initialBlock ω).det = G.density (skyPt ω) := by
  have F : Frame (axes ω 0) (axes ω 1) (pt (skyPt ω)) := axes_frame ω
  rw [density,gramDet,det_block F]
  congr 2
  ext i j
  exact (G.initial_eq _ _ _).symm

lemma integrable_area : Integrable (fun ω => Real.sqrt (G.initialBlock ω).det) skyProb := by
  simp_rw [G.initial_area]
  exact G.density_integrable.comp_measurable continuous_skyPt.measurable

theorem measured_area :
    Real.sqrt (∫ ω, Real.sqrt (G.initialBlock ω).det ∂skyProb) = G.aC := by
  simp_rw [G.initial_area]
  rw [aC,skyMeasure,integral_map continuous_skyPt.measurable.aemeasurable
    G.density_cont.aestronglyMeasurable]

end Geometry

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
