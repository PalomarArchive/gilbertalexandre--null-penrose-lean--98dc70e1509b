module

public import NullPenrose.ShearedComplete.PolarInput

/-!
# Testing an arbitrary physical coframe

A comparison uses the canonical ray at each impact, the actual angular
derivative of the impact, and the same physical generator in adapted axes.
The horizon parameter and the impact found by the coupled degree argument
satisfy both fitting equations for this comparison.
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

structure Trial where
  a : ℝ
  b : V3 → V3
  ha : 0 < a
  hb : ContDiff ℝ 2 b
  htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0
  sub : ∀ θ φ, Real.sqrt (sqS b θ φ) < dc a

namespace Trial

variable (Q : Trial)

def angle (ω : ℝ × ℝ) : ℝ := ψ Q.b ω.1 ω.2

lemma sub_sq (ω : ℝ × ℝ) : sqS Q.b ω.1 ω.2 < dc Q.a ^ 2 :=
  (Real.sqrt_lt (dot_self_nonneg' _) (dc_pos Q.ha).le).mp (Q.sub _ _)

lemma uniform_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S2,
    Real.sqrt (Q.b x ⬝ᵥ Q.b x) ≤ dc Q.a - δ := by
  have hc : Continuous (fun x => Real.sqrt (Q.b x ⬝ᵥ Q.b x)) :=
    (Q.hb.continuous.dotProduct Q.hb.continuous).sqrt
  obtain ⟨z,hz,hm⟩ := isCompact_S2.exists_isMaxOn ⟨_,north_mem_S2⟩ hc.continuousOn
  have h : Real.sqrt (Q.b z ⬝ᵥ Q.b z) < dc Q.a := by
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz
    exact Q.sub θ φ
  exact ⟨_, sub_pos.mpr h, fun x hx => by rw [sub_sub_cancel]; exact hm hx⟩

end Trial

def Solution.trial {u : V3 → ℝ} {F G : ℝ → Arg → ℝ} (P : Solution u F G) : Trial :=
  ⟨P.a, P.b, P.ha, P.hb, P.tangent, P.sub⟩

lemma Shape.regular (S : Shape) : Regular univ S.D where
  continuous := (S.smooth.continuous.comp continuous_swap).continuousOn
  diff s x _ := (contDiff_slice S.smooth s).differentiable (by norm_num) x
  derivative := by
    apply continuousOn_clm_apply.mpr
    intro v
    have hc := (S.smooth.continuous_fderiv (by norm_num)).comp continuous_swap
    refine (hc.clm_apply (continuous_const (y := ((0:ℝ),v)))).continuousOn.congr (fun p _ => ?_)
    exact fderiv_slice (S.smooth.differentiable (by norm_num) (p.2,p.1)) v

namespace Polar

variable (S : Polar) (Q : Trial)

def tested (ω : ℝ × ℝ) : NonzeroImpactRay where
  X := Turn.ray (Q.angle ω) (S.X ω)
  a := Q.a
  d := Real.sqrt (sqS Q.b ω.1 ω.2)
  R := rayY Q.a (sqS Q.b ω.1 ω.2)
  hr := RoundRay.isRay_round Q.ha (dot_self_nonneg' _) (Q.sub_sq ω)
  hR0 := RoundRay.rayY_zero_round Q.ha (dot_self_nonneg' _) (Q.sub_sq ω)
  hα₂c := S.hα₂c ω
  hβ₂c := continuousOn_const.mul (S.hβ₂c ω)
  H := Hadapt Q.b ω.1 ω.2

lemma tested_frame (ω : ℝ × ℝ) (s : ℝ) :
    frame (S.tested Q ω) s = Turn.matrix (Q.angle ω) (E (S.X ω) s) :=
  turn_E _ _ _

lemma tested_optical (ω : ℝ × ℝ) (s : ℝ) :
    optical (S.tested Q ω) s = Turn.matrix (Q.angle ω) (expansion (S.X ω) s) := by
  rw [← expansion_eq]
  exact turn_expansion _ _ _

def comparison : GraphCoframe where
  a := Q.a
  b := Q.b
  hb := Q.hb
  htan := Q.htan
  u := S.u
  T := S.T
  hu := S.delay.of_le (by norm_num)
  hT := S.time.of_le (by norm_num)
  D := S.D
  U := univ
  hU _ _ := univ_mem
  hD := S.toShape.regular
  ray := S.tested Q
  aligned _ := ⟨rfl,rfl,rfl⟩
  radius := S.radius
  graph := S.graph
  realize ω s hs := by
    rw [S.tested_frame]
    exact Turn.represents _ (S.realize ω s hs)

lemma comparison_radius (ω : ℝ × ℝ) (s : ℝ) :
    ((S.comparison Q).ray ω).X.r s = (S.X ω).r s := Turn.ray_r _ _ _

def solution : S.toShape.Matched S.u := Classical.choice S.fit

def fittedOptics : GraphCoframe := S.comparison S.solution.trial

lemma fit_mean : (∫ ω, intercept S.fittedOptics.a
      (Real.sqrt (sqS S.fittedOptics.b ω.1 ω.2)) ∂skyProb) =
    ∫ ω, (S.fittedOptics.ray ω).X.u ∂skyProb := by
  simp_rw [S.fittedOptics.radius]
  exact S.solution.mean

lemma fit_plus (ω : ℝ × ℝ) : (S.fittedOptics.ray ω).ζr = S.solution.ζ :=
  Shape.fit_plus (S := S.toShape) (G := S.fittedOptics) rfl rfl S.solution rfl rfl ω

theorem exists_fitted : ∃ (Q : Trial) (ζ : ℂ),
    (∫ ω, intercept Q.a (Real.sqrt (sqS Q.b ω.1 ω.2)) ∂skyProb) =
      (∫ ω, (S.X ω).u ∂skyProb) ∧
    ∀ ω, ((S.comparison Q).ray ω).ζr = ζ :=
  ⟨S.solution.trial, S.solution.ζ, S.fit_mean, S.fit_plus⟩

end Polar


end

end NullPenrose.ShearedFit
