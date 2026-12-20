module

public import NullPenrose.ShearedComplete.AngularMetric

/-!
# The angular Ricci identity for a generated coframe

Both components of the mixed Ricci covector computed from the coframe
coincide with W′+θW+div B−dθ computed from the original metric and its
ordinary first and second derivatives.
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
open Polar

lemma identify_jet {M V : M2} (hm : M.det ≠ 0) {D H dA : Jet}
    (he : mixed M (V * inverse M) D dA = H) :
    dA = Parallel.opticalJet M V D H := by
  rw [← he]
  funext i
  rw [Parallel.opticalJet,mixed,add_sub_cancel_right,Matrix.mul_assoc,
    inverse_right _ hm,Matrix.mul_one]

lemma project_deriv {W : Base → V3} (hW : ContDiff ℝ 1 W)
    (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    HasDerivAt (fun t => components W.curry ω t i)
      (project (axes ω) (radial W (s,nVec ω.1 ω.2)) i) s :=
  (hasDerivAt_dot (radial_deriv (hW.differentiable one_ne_zero (s,nVec ω.1 ω.2)))
    (hasDerivAt_const s (axes ω i))).congr_deriv (by rw [dotProduct_zero,add_zero]; rfl)

namespace ScreenMetric

variable (S : ScreenMetric) (h : S.NullConvergence) (W : Base → V3)
    (e : Base → ℝ) (p : V3 → ℝ) (hW : ContDiff ℝ 1 W) (he : Continuous e)
    (hp : Continuous p) (ω : ℝ × ℝ) {s : ℝ}

lemma trace_shape (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    Matrix.trace (S.B ω s) = Matrix.trace
      (skyBlock (radial S.Q) ω s * inverse (skyBlock S.Q ω s)) := by
  rw [S.B_eq ω hs,Matrix.trace_mul_comm]

theorem mixed_eq (hs : s ∈ Ioo 0 (S.T (nVec ω.1 ω.2))) :
    project (axes ω) ((S.incoming h W e p hW he hp).mixedRicci (s,nVec ω.1 ω.2)) =
      S.Jm W ω s := by
  let C := S.coframe h
  let I := S.incoming h W e p hW he hp
  let M := skyBlock S.Q ω s
  let V := skyBlock (radial S.Q) ω s
  let D := angularJet S.Q ω s
  let H := angularJet (radial S.Q) ω s
  let J := project (axes ω) (I.mixedRicci (s,nVec ω.1 ω.2))
  have hc := Ioo_subset_Icc_self hs
  have ho : s ∈ Ico 0 (S.T (nVec ω.1 ω.2)) := ⟨hs.1.le,hs.2⟩
  have hm : E (C.polar.X ω) s = M := S.polar_frame h ω hs.2.le
  have ha : expansion (C.polar.X ω) s = V * inverse M := by
    rw [expansion_matrix,hm]
    exact congrArg (· * inverse M) (S.polar_velocity h ω hs.2.le)
  have hj : C.polar.d ω s = D := C.polar_jet ω s
  obtain ⟨dA,hd,hw⟩ := I.momentum ω s hs
  change ∀ i j k, HasDerivAt (fun t => C.polar.d ω t i j k)
    (mixed (E (C.polar.X ω) s) (expansion (C.polar.X ω) s) (C.polar.d ω s) dA i j k) s at hd
  rw [hm,ha,hj] at hd
  have hh : mixed M (V * inverse M) D dA = H := by
    funext i
    exact HasMatrixDerivAt.unique (hd i) (C.polar_jet_deriv ω s i)
  have hda := identify_jet (S.Q_positive ω hc).ne' hh
  change ∀ i, HasDerivAt (fun t => components W.curry ω t i)
    (rhs (E (C.polar.X ω) s) (expansion (C.polar.X ω) s) (C.polar.d ω s) dA
      (components W.curry ω s) J i) s at hw
  rw [hm,ha,hj,hda] at hw
  have hβ : S.beta ω s = NullConstraints.betaC M (D 0) (D 1) (V * inverse M)
      (Parallel.opticalJet M V D H 0) (Parallel.opticalJet M V D H 1) :=
    S.codazzi_eq ω ho
  have ht : Matrix.trace (S.B ω s) = (V * inverse M) 0 0 + (V * inverse M) 1 1 := by
    rw [S.trace_shape ω hc,Matrix.trace,Fin.sum_univ_two]
    rfl
  ext i
  have hh' := (hw i).unique (project_deriv hW ω s i)
  rw [rhs, ← hβ] at hh'
  change J i = project (axes ω) (radial W (s,nVec ω.1 ω.2)) i +
    Matrix.trace (S.B ω s) * components W.curry ω s i + S.beta ω s i
  rw [← hh',ht]
  ring

end ScreenMetric


end

end NullPenrose.ShearedFit
