module

public import NullPenrose.ShearedComplete.D3Weights

/-!
# Ambient estimates for sky transport over an infinite ray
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


lemma dot_bound {u v : V3} (hv : ‖v‖ ≤ 1) : |u ⬝ᵥ v| ≤ 3*‖u‖ := by
  simp only [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ‖u‖) (fun i _ => ?_)).trans ?_
  · rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact (mul_le_mul (norm_le_pi_norm u i) ((norm_le_pi_norm v i).trans hv)
      (norm_nonneg _) (norm_nonneg _)).trans (mul_one _).le
  · simp

lemma block_bound {U : Fin 2 → V3} (hU : ∀ i, ‖U i‖ ≤ 1) (A : Endo) (i j : Fin 2) :
    |block U A i j| ≤ 3*‖A‖ := by
  refine (dot_bound (u := A (U j)) (hU i)).trans ?_
  gcongr
  exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hU j) (norm_nonneg _)).trans
    (mul_one _).le)

lemma adj_bound {A : M2} {q : ℝ} (hA : ∀ i j, |A i j| ≤ q) (i j : Fin 2) :
    |adj A i j| ≤ q := by
  fin_cases i <;> fin_cases j <;> simp [adj] <;> exact hA _ _

lemma unit_basis {U : Fin 2 → V3} {x : V3} (h : Frame (U 0) (U 1) x) (i : Fin 2) :
    ‖U i‖ ≤ 1 := by
  apply norm_le_one_of_dot
  fin_cases i
  · exact h.hu
  · exact h.hv


lemma jet_bound {U : Fin 2 → V3} {x : V3} (h : Frame (U 0) (U 1) x)
    (C : V3 → Endo) (i j k : Fin 2) :
    |Momentum.jet U x C i j k| ≤ 3 * ‖fderiv ℝ C x‖ := by
  apply adj_bound
  intro p q
  refine (block_bound (unit_basis h) _ p q).trans ?_
  gcongr
  exact ((fderiv ℝ C x).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (unit_basis h i) (norm_nonneg _)).trans (mul_one _).le)

lemma columns_bound {U : Fin 2 → V3} {x : V3} (h : Frame (U 0) (U 1) x)
    (C : V3 → Endo) (i : Fin 2) :
    |L (Momentum.jet U x C) i| ≤ 6 * ‖fderiv ℝ C x‖ := by
  have hh := jet_bound h C
  fin_cases i
  · exact (abs_sub _ _).trans ((add_le_add (hh 0 1 1) (hh 1 1 0)).trans (by linarith))
  · exact (abs_sub _ _).trans ((add_le_add (hh 1 0 0) (hh 0 0 1)).trans (by linarith))


lemma H_bound {θ : Voltage} (Z : Test θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω i j, |Z.H ω i j| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_S2.exists_bound_of_continuousOn
    (Z.hb.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨3*|C|,by positivity,fun ω i j => ?_⟩
  rw [Test.H,Hadapt_apply]
  exact (block_bound (unit_basis (hat_frame Z.b ω.1 ω.2)) _ i j).trans
    (mul_le_mul_of_nonneg_left ((hC _ (nVec_dot_self _ _)).trans (le_abs_self _)) (by norm_num))

lemma scale_bound {θ : Voltage} (Z : Test θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, |Z.d ω| ≤ C :=
  ⟨4*Z.a,by have := Z.ha; positivity,fun ω => by
    rw [Test.d,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Z.domain ω).sqrt_le⟩


lemma wedge_le {x y : Plane} {a b : ℝ}
    (hx : ∀ i, |x i| ≤ a) (hy : ∀ i, |y i| ≤ b) :
    |wedge x y| ≤ 2*a*b := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have ha := (abs_nonneg _).trans (hx 0)
  exact (add_le_add (mul_le_mul (hx 0) (hy 1) (abs_nonneg _) ha)
    (mul_le_mul (hx 1) (hy 0) (abs_nonneg _) ha)).trans (by linarith)

lemma linear_abs_estimate {M H : M2} {d k K col a b m h s : ℝ}
    (hs : 0 ≤ s)
    (hd : |d| ≤ a) (hc : |col| ≤ b) (hM : ∀ i j, |M i j| ≤ m*(s+1))
    (hH : ∀ i j, |H i j| ≤ h) :
    |linear M H d k K col| ≤ (a*b + 2*m*h) * ((|k|+|K|)*(s+1)) := by
  have hk := abs_nonneg k
  have hK := abs_nonneg K
  have ha := (abs_nonneg _).trans hd
  have hb := (abs_nonneg _).trans hc
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hd hk) hc (abs_nonneg _) (mul_nonneg ha hk)
  have h₂ := mul_le_mul_of_nonneg_left (wedge_le (hM 0) (hH 1)) hk
  have h₃ := mul_le_mul_of_nonneg_left (wedge_le (hH 0) (hM 1)) hK
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  have h₄ : 0 ≤ a*b*(|k| * s + |K| * (s+1)) := by positivity
  linarith

lemma linear_estimate {M H : M2} {d k K col a b m h s : ℝ}
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hK : 0 ≤ K)
    (hd : |d| ≤ a) (hc : |col| ≤ b) (hM : ∀ i j, |M i j| ≤ m*(s+1))
    (hH : ∀ i j, |H i j| ≤ h) :
    |linear M H d k K col| ≤ (a*b + 2*m*h) * ((k+K)*(s+1)) := by
  simpa only [abs_of_nonneg hk,abs_of_nonneg hK] using
    linear_abs_estimate (k := k) (K := K) hs hd hc hM hH

end RN


end

end NullPenrose.ShearedFit
