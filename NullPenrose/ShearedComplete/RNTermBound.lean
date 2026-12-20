module

public import NullPenrose.ShearedComplete.RNTerm

/-!
# Uniform angular estimates for translated moment summands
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

namespace Term

variable {θ : Voltage} (P : Term θ) {a s C M l : ℝ} {p q : Arg}

lemma point_bound (h : Sub θ a (impact p)) (hx : p.1 ∈ S2)
    (ho : p.2 ⬝ᵥ q.2 = 0) (hq : ‖q.1‖ ≤ 1) (hv : ‖q.2‖ ≤ Real.sqrt (impact p))
    (hs : s ∈ Icc 0 (P.endTime p)) (hA : BoundedAmplitude P.T P.A C)
    (hm : 0 ≤ M) (hw : |P.W a (impact p) s| * (Real.sqrt (impact p))^P.n ≤ M) :
    |P.dens a p s| ≤ M*C ∧ |fderiv ℝ (fun z => P.dens a z s) p q| ≤ M*C := by
  let d := Real.sqrt (impact p)
  obtain ⟨r,t,hr,ht,hrp,htq⟩ := unit_dilate hx hq hv
  have hsr : s ∈ Icc 0 (P.T r.1) := by rw [← hrp] at hs; exact hs
  obtain ⟨ha,hb⟩ := hA r hr s hsr
  have he := dilate_deriv P.hA (P.degree d) r t s
  have hd := P.degree d r s
  change dilate d r = p at hrp
  change dilate d t = q at htq
  rw [hrp,htq] at he
  rw [hrp] at hd
  have hh : 0 ≤ d := Real.sqrt_nonneg _
  have hh' (z : ℝ) (hz : |z| ≤ C) : |P.W a (impact p) s * (d^P.n*z)| ≤ M*C := by
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hh _), ← mul_assoc]
    exact mul_le_mul hw hz (abs_nonneg _) hm
  rw [P.diff_dens h hs.1 ho, dens, hd, he]
  exact ⟨hh' _ ha,hh' _ (hb t ht)⟩

lemma segment_bound {t T : ℝ} (ht : |t| ≤ T) (hM : 0 ≤ M) {F : ℝ → ℝ}
    (hf : ∀ s ∈ Icc 0 t, |F s| ≤ M) :
    |∫ s in (0:ℝ)..max 0 t, F s| ≤ M*T := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
  swap
  · rw [sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact mul_le_mul_of_nonneg_left (max_le ((abs_nonneg _).trans ht)
      ((le_abs_self _).trans ht)) hM
  rw [uIoc_of_le (le_max_left _ _)]
  intro s hs
  rw [Real.norm_eq_abs]
  exact hf s ⟨hs.1.le,(le_max_iff.mp hs.2).resolve_left hs.1.not_ge⟩

lemma time_bound {D : ℝ} (hD : ‖fderiv ℝ P.T p.1‖ ≤ D) (hq : ‖q.1‖ ≤ 1) :
    |fderiv ℝ P.endTime p q| ≤ D := by
  have hd := ((P.hT.differentiable (by norm_num) p.1).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := V3) (F := V3))).fderiv
  change fderiv ℝ P.endTime p = _ at hd
  rw [hd, ← Real.norm_eq_abs]
  exact ((fderiv ℝ P.T p.1).le_opNorm q.1).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hq).trans hD)

theorem kernel (hl : 0 < l) : ∃ m : ℝ, 0 ≤ m ∧ ∃ K : Kernel θ l m, K.Q = P.corr := by
  obtain ⟨M, hm, hw⟩ := P.bounded l hl
  obtain ⟨C, hc, hA⟩ := bounded_amplitude P.hT P.hA
  obtain ⟨t,d,ht,hd⟩ := exists_C2_bounds P.hT
  have ht0 := (abs_nonneg _).trans (ht _ north_mem_S2)
  have hd0 := (norm_nonneg _).trans (hd _ north_mem_S2)
  have hmc := mul_nonneg hm hc
  have h' : M*C*t ≤ M*C*t + M*C*d := le_add_of_nonneg_right (mul_nonneg hmc hd0)
  refine ⟨M*C*t + M*C*d,by positivity,⟨P.corr,fun _ _ h => (P.smooth_corr h).continuousAt,
    ?_,?_,?_⟩,rfl⟩
  · intro a p h
    have hv := (P.smooth_corr h).comp p
      (show ContDiffAt ℝ 2 (fun r => (a,r)) p by fun_prop)
    exact hv
  · intro a p ha h hx
    refine (segment_bound (ht _ hx) hmc ?_).trans h'
    intro s hs
    exact (P.point_bound h hx (q := 0) (by simp) (by simp) (by simp)
      hs hA hm (hw ha h hs.1)).1
  intro a p ha h hx q ho hq hv
  rw [P.derivative h q]
  refine (abs_add_le _ _).trans (add_le_add (segment_bound (ht _ hx) hmc ?_) ?_)
  · exact fun s hs => (P.point_bound h hx ho hq hv hs hA hm (hw ha h hs.1)).2
  split
  · rename_i hp
    rw [abs_mul]
    exact mul_le_mul (P.point_bound h hx ho hq hv ⟨hp.le,le_rfl⟩ hA hm
        (hw ha h hp.le)).1 (P.time_bound (hd _ hx) hq) (abs_nonneg _) hmc
  · rw [abs_zero]
    exact mul_nonneg hmc hd0

end Term

end RN


end

end NullPenrose.ShearedFit
