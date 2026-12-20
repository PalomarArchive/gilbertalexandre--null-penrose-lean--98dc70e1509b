module

public import NullPenrose.ShearedComplete.ResolutionReadings
public import NullPenrose.ShearedComplete.ResolutionUpper

/-!
# The sharp radius for arbitrary competitors with finite angular observations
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
open scoped ContDiff

namespace Resolution

open ZonalCaps

/-- In the larger class only the terminal electric energy is used. In the
smaller class all data are smooth, the initial pressure vanishes and the
purely electric field obeys the null Maxwell constraint on every generator. -/
def attainable (ν Q E R : ℝ) (N : ℕ) (pure : Bool) : Set ℝ :=
  {a | ∃ (S : ScreenMetric) (W : Base → V3) (e p X : Base → ℝ),
    a = S.aC ∧ ContDiff ℝ 1 W ∧ Continuous e ∧ Continuous p ∧ Continuous X ∧
    S.Dominant W e ∧ (∀ x ∈ S2, 0 ≤ p (0,x)) ∧ S.Cross S.intrinsicGauss W e p ν ∧
    (∀ x ∈ S2, X (S.T x,x)^2 ≤ e (S.T x,x)) ∧
    (∀ w : ℝ × ℝ, let x := nVec w.1 w.2
      S.R x = R ∧ S.rawKg w.1 w.2 = 1/R^2 ∧ S.rawZ W x = 0 ∧
      divS (S.rawZ W) w.1 w.2 = 0 ∧ skyBlock (radial S.q) w (S.T x) = (2*R) • (1:M2)) ∧
    (∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ N →
      (∫ w, X (S.T (nVec w.1 w.2),nVec w.1 w.2) * ChargedResolution.test f w ∂skyProb) =
        Q / R^2 * (∫ w, ChargedResolution.test f w ∂skyProb) ∧
      (∫ w, S.rawPg W p w.1 w.2 * ChargedResolution.test f w ∂skyProb) =
        (E-R-ν*R^3)/R^2 * (∫ w, ChargedResolution.test f w ∂skyProb)) ∧
    (pure = true → ContDiff ℝ ∞ S.T ∧ ContDiff ℝ ∞ S.q ∧ ContDiff ℝ ∞ W ∧
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ X ∧ (∀ x, p (0,x) = 0) ∧
      ∀ w : ℝ × ℝ, let x := nVec w.1 w.2
        ∀ s ∈ Icc 0 (S.T x), S.j w s = 0 ∧ S.Jm W w s = 0 ∧
        e (s,x) = X (s,x)^2 ∧ S.rawVolume (s,x) * X (s,x) = S.rawVolume (0,x) * X (0,x))}

variable {ν Q E R a : ℝ} {N : ℕ} {pure : Bool}

theorem attainable_lt (hν : 0 ≤ ν) (hQ : 0 < Q) (hr : 0 < R)
    (h : a ∈ attainable ν Q E R N pure) : a + ν * a ^ 3 < E := by
  obtain ⟨S,W,e,p,X,rfl,hW,he,hp,_,hd,h₀,hc,hX,hg,hm,_⟩ := h
  have h := hm 1 (by simp)
  simp only [ChargedResolution.test,map_one,mul_one,ChargedResolution.integral_const_sky] at h
  refine strict_upper S W e p X hW he hp hd h₀ hc hν hX ?_ ?_
  · rw [h.1]
    exact (div_pos hQ (pow_pos hr 2)).ne'
  have hi := S.energy_integrable W e p hW he hp hd h₀ hc
  refine pressure_mean hr hi (fun w => ?_) h.2
  obtain ⟨h₁,h₂,h₃,h₄,-⟩ := hg w
  dsimp only [ScreenMetric.rawMeasured]
  rw [h₁,h₂,h₃,h₄,zero_dotProduct,mul_zero,zero_div,add_zero,add_zero]
  field_simp [hr.ne']

theorem Lens.attains (A : Lens)
    (hobs : ∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ N →
      smean (fun x => A.G x * MvPolynomial.eval x f) =
        Q * smean (fun x => MvPolynomial.eval x f) ∧
      (∫ w, chDensity A.ν A.R A.u A.G w.1 w.2 * ChargedResolution.test f w ∂skyProb) =
        E * smean (fun x => MvPolynomial.eval x f)) :
    √(smean fun x => A.u x ^ 2) ∈ attainable A.ν Q E A.R N pure := by
  refine ⟨A.S,A.W,fun z => A.P z ^ 2,A.pressure,A.P,A.area.symm,A.smooth_W,
    A.cont_P.pow 2,A.smooth_pressure.continuous,A.cont_P,A.dominant,
    fun x _ => (A.initial x).ge,A.cross,fun _ _ => le_rfl,?_,?_,?_⟩
  · intro w
    exact ⟨rfl,A.round _ _,congrFun A.zero_connection _,
      by simp [A.zero_connection,divS],A.shear w⟩
  · intro f hf
    have hm := (A.readings hobs).moments f hf
    simp_rw [A.pressure_end]
    exact hm
  · refine fun _ => ⟨A.smooth_time,A.smooth_screen,A.smooth_connection,A.smooth_pressure,
      A.smooth_electric,A.initial,fun w s hs =>
        ⟨A.focus w hs.1,A.current w hs.1,rfl,?_⟩⟩
    exact (A.electric w hs.1).trans (A.electric w le_rfl).symm

end Resolution

end

end NullPenrose.ShearedFit
