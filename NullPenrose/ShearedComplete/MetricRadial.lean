module

public import NullPenrose.ShearedComplete.MetricRigidity

/-!
# Schwarzschild data in the initial observing sky

Equality of the energy component with the area bound is equivalent to
the normalized radial fields on the full finite sheet.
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
    {ν : ℝ} (hc : S.Cross S.intrinsicGauss W e p ν)

def RadialFields (W : Base → V3) (e p : Base → ℝ) (ν : ℝ) : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (S.T (nVec ω.1 ω.2)),
    let x := nVec ω.1 ω.2
    let r := s + S.aC
    skyBlock S.q ω s = r^2 • (1 : M2) ∧
    Matrix.trace (S.B ω s) = 2 / r ∧
    tproj x (W (s,x)) = 0 ∧
    p (s,x) = -(1 - 2 * mν ν S.aC / r + ν * r^2) / r ∧
    S.j ω s = 0 ∧ S.Jm W ω s = 0 ∧ e (s,x) = 0

lemma expansion_trace (h : S.NullConvergence) (ω : ℝ × ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    Matrix.trace (S.B ω s) = Matrix.trace (expansion ((S.coframe h).polar.X ω) s) := by
  rw [← (S.realizes h ω hs).2.2,Matrix.trace_mul_comm,expansion_matrix]

lemma radius_of_round (h : S.NullConvergence) (ω : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2)))
    (hg : skyBlock S.q ω s = (s+S.aC)^2 • (1 : M2)) :
    ((S.coframe h).polar.X ω).r s = s+S.aC := by
  apply (sq_eq_sq₀ (((S.coframe h).polar.X ω).r_pos hs.1).le
    (add_pos_of_nonneg_of_pos hs.1 S.aC_pos).le).mp
  rw [S.polar_radius h ω hs]
  apply (sq_eq_sq₀ (S.volume_pos _).le (sq_nonneg _)).mp
  rw [S.volume_sq ω hs,hg]
  simp

include hc in
theorem radial_iff :
    (S.induced W e p hW he hp hd hp₀).SchwarzschildData ν ↔ S.RadialFields W e p ν := by
  let P := S.induced W e p hW he hp hd hp₀
  have ha : P.aC = S.aC := S.induced_area W e p hW he hp hd hp₀
  have hm (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (P.X ω).T) :
      (E (P.X ω) s)ᵀ * E (P.X ω) s = skyBlock S.q ω s :=
    (S.realizes (S.convergence hd) ω hs).1
  have ht (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (P.X ω).T) :
      Matrix.trace (S.B ω s) = Matrix.trace (expansion (P.X ω) s) :=
    S.expansion_trace (S.convergence hd) ω hs
  have hj (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (P.X ω).T) :
      (P.X ω).j s = S.j ω s := (S.realizes (S.convergence hd) ω hs).2.1
  have hₚ := S.intrinsic_pressure W e p hW he hp hd hp₀ ν hc
  have hJ := S.induced_current W e p hW he hp hd hp₀
  constructor
  · intro h ω s hs
    dsimp only
    rw [← ha,← hm ω hs,ht ω hs,← hj ω hs,← hJ ω hs,← hₚ ω hs]
    exact ⟨h.metric ω s hs,h.theta ω s hs,tproj_zero (axes_frame ω) (h.connection ω s hs),
      h.pressure ω s hs,h.density ω s hs,h.current ω s hs,h.energy ω s hs⟩
  · intro h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro ω s hs
      rw [ha]
      exact S.radius_of_round (S.convergence hd) ω hs (h ω s hs).1
    · intro ω s hs
      rw [ha,hm ω hs]
      exact (h ω s hs).1
    · intro ω s hs
      rw [ha,← ht ω hs]
      exact (h ω s hs).2.1
    · intro ω s hs
      dsimp only
      rw [ha,hₚ ω hs]
      exact (h ω s hs).2.2.2.1
    · intro ω s hs
      change project (axes ω) (W (s,nVec ω.1 ω.2)) = 0
      rw [← project_tangent (axes_frame ω),(h ω s hs).2.2.1]
      ext i
      simp [project]
    · intro ω s hs
      rw [hj ω hs]
      exact (h ω s hs).2.2.2.2.1
    · intro ω s hs
      rw [hJ ω hs]
      exact (h ω s hs).2.2.2.2.2.1
    · exact fun ω s hs => (h ω s hs).2.2.2.2.2.2


include hW he hp hd hp₀ hc in
theorem fixed_equality (hν : 0 ≤ ν) :
    SkyMomentum.energy (S.rawMeasured W p ν) = mν ν S.aC ↔ S.RadialFields W e p ν := by
  rw [← S.intrinsic_measured W e p hW he hp hd hp₀ ν hc,
    ← S.induced_area W e p hW he hp hd hp₀]
  exact ((S.induced W e p hW he hp hd hp₀).fixed_equality hν).trans
    (S.radial_iff W e p hW he hp hd hp₀ hc)

end ScreenMetric


end

end NullPenrose.ShearedFit
