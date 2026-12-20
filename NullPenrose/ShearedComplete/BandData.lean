module

public import NullPenrose.ShearedComplete.ResolutionSupremum
public import NullPenrose.ShearedComplete.MaxwellDominant

/-!
# The charged characteristic data behind a finite angular observation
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


/-- A charged characteristic cylinder satisfying both Maxwell constraints
and the dominant condition for the residual source. The optical equations
are evaluated using angular derivatives of the actual level metric. -/
structure Band (ν : ℝ) where
  S : ScreenMetric
  W : Base → V3
  e : Base → ℝ
  p : Base → ℝ
  D : RN.Maxwell.Field
  connection : ContDiff ℝ 1 W
  energy : Continuous e
  pressure : Continuous p
  initial : ∀ x ∈ S2, 0 ≤ p (0,x)
  cross : S.Cross S.intrinsicGauss W e p ν
  maxwell : S.ClosedFields D
  matter : ∀ w : RN.Angle, ∀ s ∈ Icc 0 (S.T (RN.sky w)), S.remaining W e D w s

namespace Band

variable {ν Q E R : ℝ} {N : ℕ} (B : Band ν)

/-- Fixed terminal section and prescribed moments of the pressure and
normal electric component. Other field components and incoming shear
are constrained on the spacetime chart itself. -/
structure Readout (Q E R : ℝ) (N : ℕ) : Prop where
  round : ∀ x ∈ S2, B.S.R x = R
  connection : ∀ x ∈ S2, B.S.rawZ B.W x = 0
  shear : ∀ w, skyBlock (radial B.S.q) w (B.S.T (RN.sky w)) = (2*R) • (1:M2)
  moments : ∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ N →
    (∫ w, B.D.p (B.S.T (RN.sky w),RN.sky w) * ChargedResolution.test f w ∂skyProb) =
      Q / R^2 * (∫ w, ChargedResolution.test f w ∂skyProb) ∧
    (∫ w, B.S.rawPg B.W B.p w.1 w.2 * ChargedResolution.test f w ∂skyProb) =
      (E-R-ν*R^3)/R^2 * (∫ w, ChargedResolution.test f w ∂skyProb)

lemma terminal_energy {x : V3} (hx : x ∈ S2) :
    B.D.p (B.S.T x,x)^2 ≤ B.e (B.S.T x,x) := by
  obtain ⟨t,f,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have he := B.matter (t,f) (B.S.T (nVec t f)) ⟨(B.S.hT _ hx).le,le_rfl⟩
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (sub_nonneg.mp he.2.1)

lemma zero_div (h : B.Readout Q E R N) (t f : ℝ) :
    divS (B.S.rawZ B.W) t f = 0 := by
  obtain ⟨A,hA,ha⟩ := B.S.extend_Z B.W B.connection
  have hv := divS_congr_S2 (g := fun _ => 0) hA contDiff_const
    (fun _ _ => ((ha _ (nVec_dot_self _ _)).eq_of_nhds).trans
      (h.connection _ (nVec_dot_self _ _))) t f
  rw [divS,(ha _ (nVec_dot_self t f)).fderiv_eq (𝕜 := ℝ)] at hv
  simpa [divS] using hv

lemma curvature (h : B.Readout Q E R N) (t f : ℝ) :
    B.S.rawKg t f = 1/R^2 := by
  obtain ⟨r,hr,hp,hg⟩ := B.S.radius_near
  have he := lapS_sphere (g := fun _ => Real.log R)
    (hr.log (fun x => (hp x).ne')) contDiff_const
    (fun _ _ => congrArg Real.log (((hg _ (nVec_dot_self _ _)).eq_of_nhds).trans
      (h.round _ (nVec_dot_self _ _)))) t f
  rw [ScreenMetric.rawKg,← lapS_near (f := fun x => Real.log (r x)) (g := fun x => Real.log (B.S.R x))
    ((hg _ (nVec_dot_self t f)).fun_comp Real.log),
    he,Lens.lap_constant,h.round _ (nVec_dot_self _ _),sub_zero]

lemma in_upper_class (h : B.Readout Q E R N) :
    B.S.aC ∈ attainable ν Q E R N false :=
  ⟨B.S,B.W,B.e,B.p,B.D.p,rfl,B.connection,B.energy,B.pressure,B.D.hp,
    B.S.dominant_of_remaining B.W B.e B.D B.matter,B.initial,B.cross,fun _ hx => B.terminal_energy hx,
    fun w => ⟨h.round _ (nVec_dot_self _ _),B.curvature h _ _,h.connection _ (nVec_dot_self _ _),
      B.zero_div h _ _,h.shear w⟩,h.moments,by simp⟩

lemma strict (h : B.Readout Q E R N) (hν : 0 ≤ ν) (hQ : 0 < Q) (hR : 0 < R) :
    B.S.aC + ν*B.S.aC^3 < E :=
  attainable_lt hν hQ hR (B.in_upper_class h)

end Band

end Resolution


end

end NullPenrose.ShearedFit
