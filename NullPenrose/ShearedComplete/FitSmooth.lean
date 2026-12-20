module

public import NullPenrose.ShearedComplete.FitEnd

/-!
# # Smooth fitted impact on a one-break sky

The smooth solution has the same impact on every generator as the initial
C² solution. Consequently the smooth fit retains the comparison length,
complex shooting constant, and both moment equations.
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


namespace RN


open AngularRegularity

namespace D2

namespace Datum

variable (S : Datum) {Z : Test uncharged} {ζ : ℂ} {R : ℝ}

lemma equations (hf : S.complete.Matched Z ζ) (hr : ∀ x ∈ S2, S.T x ≤ R) :
    Equations Z ζ S.delayField (S.moment Probe.trace Z.a R) (S.moment Probe.twist Z.a R) := by
  have he := S.layered.equations hf
  constructor
  · intro ω
    have hx : sky ω ∈ S2 := nVec_dot_self _ _
    rw [S.delayField_eq hx,S.moment_eq Probe.trace (Z.sub_at hx) hx (hr _ hx)]
    exact he.divergence ω
  intro ω
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  rw [S.moment_eq Probe.twist (Z.sub_at hx) hx (hr _ hx)]
  exact he.curl ω

variable {S}

lemma Smooth.coefficients (h : S.Smooth) (hr : ∀ x ∈ S2, S.T x ≤ R) (n : ℕ) :
    Coefficients Z n S.delayField (S.moment Probe.trace Z.a R) (S.moment Probe.twist Z.a R) := by
  intro x hx
  exact ⟨(h.delay x hx).of_le (by simp),
    (h.moment_at Probe.trace_all (Z.sub_at hx) hx hr).of_le (by simp),
    (h.moment_at Probe.twist_all (Z.sub_at hx) hx hr).of_le (by simp)⟩


/-- The gain-of-one estimate can be iterated without changing the fitted
rays, even when the first derivatives of E jump at the break. -/
theorem improve_smooth (h : S.Smooth) (hf : S.complete.Matched Z ζ) :
    ∃ Y, Improved S.complete Z ζ Y ∧ ContDiff ℝ (⊤ : ℕ∞) Y.b := by
  obtain ⟨R,hr⟩ := S.maximal_time
  have he := S.equations hf hr
  obtain ⟨hb,hy⟩ := (angular_source Z).smooth
    (fun n => (he.formulas (h.coefficients hr n)).1)
    (fun n => (he.formulas (h.coefficients hr n)).2)
  exact ⟨_,improve hf (hb.of_le (by norm_num)) hy,hb⟩

theorem fit_smooth (h : S.Smooth) :
    ∃ (Z : Test uncharged) (ζ : ℂ), S.complete.Matched Z ζ ∧ ContDiff ℝ (⊤ : ℕ∞) Z.b := by
  obtain ⟨_,ζ,hf⟩ := S.fit
  obtain ⟨Y,hy,hb⟩ := improve_smooth h hf
  exact ⟨Y,ζ,hy.2.2,hb⟩

end Datum

end D2


theorem peak_uncharged : peak uncharged = 4/27 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z,hz,he⟩ := critical_point uncharged
    rw [← he]
    norm_num [barrier,factor,uncharged]
    nlinarith [mul_nonneg (sq_nonneg (z-2/3)) (show 0 ≤ z+1/3 by linarith [hz.1])]
  have ht := barrier_le uncharged (show (2/3:ℝ) ∈ Icc 0 1 by norm_num)
  norm_num [barrier,factor,uncharged] at ht
  exact ht

theorem Test.max_impact (Z : Test uncharged) :
    sSup ((fun x => √(Z.y x)) '' S2) < 3*√3*Z.a/2 := by
  have hc : Continuous (fun x => √(Z.y x)) := (contDiff_dot Z.hb Z.hb).continuous.sqrt
  have hn : S2.Nonempty := ⟨nVec 0 0,nVec_dot_self _ _⟩
  obtain ⟨x,hx,he⟩ := (isCompact_S2.image hc).sSup_mem (hn.image _)
  rw [← he]
  have h := (Z.sub_at hx).lt
  rw [limit2,peak_uncharged] at h
  have ha := Z.ha
  apply (Real.sqrt_lt' (by positivity : 0 < 3*√3*Z.a/2)).mpr
  convert h using 1
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  ring


/-- The fitted triple with the regularity and strict critical margin of
the smooth one-break theorem. -/
theorem D2.Datum.fit_exact {S : D2.Datum} (h : S.Smooth) :
    ∃ (Z : Test uncharged) (ζ : ℂ), S.complete.Matched Z ζ ∧
      ContDiff ℝ (⊤ : ℕ∞) Z.b ∧ sSup ((fun x => √(Z.y x)) '' S2) < 3*√3*Z.a/2 := by
  obtain ⟨Z,ζ,hf,hb⟩ := D2.Datum.fit_smooth h
  exact ⟨Z,ζ,hf,hb,Z.max_impact⟩

/-- For finitely many atom-free graphs the same fit admits a
half-Hölder Hessian, with the identical strict critical margin. -/
theorem Atom.Sheet.fit_exact (S : Atom.Sheet) :
    ∃ (Z : Test uncharged) (ζ : ℂ), S.complete.Matched Z ζ ∧ HolderField Z.b ∧
      sSup ((fun x => √(Z.y x)) '' S2) < 3*√3*Z.a/2 := by
  obtain ⟨Z,ζ,hf,hb⟩ := S.fit_holder
  exact ⟨Z,ζ,hf,hb,Z.max_impact⟩

end RN


end

end NullPenrose.ShearedFit
