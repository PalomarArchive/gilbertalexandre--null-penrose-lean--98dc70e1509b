module

public import NullPenrose.ShearedComplete.D3Ray

/-!
# Asymptotic coframe, area and expansion estimates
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


lemma scaled_limit {f : ℝ → ℂ}
    (h : Tendsto (fun t : ℝ => (t:ℂ)*f t) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he := ht.ofReal.mul h
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht'.ne']

lemma ofPM_tends {α β : ℝ → ℂ} {a b : ℂ}
    (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b)) (i j : Fin 2) :
    Tendsto (fun t => ofPM (α t) (β t) i j) atTop (𝓝 (ofPM a b i j)) := by
  have ha := (Complex.continuous_re.tendsto _).comp hα
  have hi := (Complex.continuous_im.tendsto _).comp hα
  have hb := (Complex.continuous_re.tendsto _).comp hβ
  have hj := (Complex.continuous_im.tendsto _).comp hβ
  fin_cases i <;> fin_cases j
  · exact ha.add hb
  · exact hj.sub hi
  · exact hi.add hj
  · exact ha.sub hb

namespace D3Ray

variable (X : D3Ray)

lemma α₁_tends : Tendsto (fun t => X.α₁ t - 1) atTop (𝓝 0) :=
  scaled_limit X.α₁_lim

lemma β₁_tends : Tendsto X.β₁ atTop (𝓝 0) :=
  scaled_limit X.β₁_lim

lemma M_asym (i j : Fin 2) :
    Tendsto (fun t => X.M t i j - t * (1:M2) i j) atTop (𝓝 (X.intercept i j)) := by
  refine (ofPM_tends X.α_lim X.β_lim i j).congr' ?_
  filter_upwards with t
  fin_cases i <;> fin_cases j <;> simp [M,ofPM] <;> ring

lemma Dm_asym (i j : Fin 2) :
    Tendsto (fun t => t * (X.Dm t i j - (1:M2) i j)) atTop (𝓝 0) := by
  have hh := ofPM_tends X.α₁_lim X.β₁_lim i j
  rw [show ofPM 0 0 i j = 0 by fin_cases i <;> fin_cases j <;> simp [ofPM]] at hh
  refine hh.congr' ?_
  filter_upwards with t
  fin_cases i <;> fin_cases j <;> simp [Dm,ofPM] <;> ring


lemma M_ratio (i j : Fin 2) :
    Tendsto (fun t => X.M t i j / t) atTop (𝓝 ((1:M2) i j)) := by
  have he := ((X.M_asym i j).div_atTop tendsto_id).add_const ((1:M2) i j)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [id_eq]
  field_simp
  ring

lemma P_asym : Tendsto (fun t => X.P t - t) atTop (𝓝 X.u) := by
  have hc := (Complex.continuous_conj.tendsto _).comp X.α_lim
  have hb := (Complex.continuous_conj.tendsto _).comp X.β_lim
  have hh := (hc.add (X.α₁_lim.add (hc.mul X.α₁_tends))).sub (hb.mul X.β₁_tends)
  have hp := (Complex.continuous_re.tendsto _).comp hh
  simp only [mul_zero,add_zero,sub_zero,Complex.conj_ofReal,Complex.ofReal_re] at hp
  refine hp.congr' ?_
  filter_upwards with t
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,P,W,
    ← Complex.ofReal_re t,← Complex.sub_re]
  congr 1
  rw [map_sub,Complex.conj_ofReal]
  simp only [Complex.ofReal_re]
  ring

lemma ρ_asym : Tendsto (fun t => (X.ρ t - t^2) / t) atTop (𝓝 (2*X.u)) := by
  have ht := ((Complex.continuous_normSq.tendsto _).comp X.α_lim).sub
    ((Complex.continuous_normSq.tendsto _).comp X.β_lim)
  have hh := (((Complex.continuous_re.tendsto _).comp X.α_lim).const_mul 2).add
    (ht.div_atTop tendsto_id)
  rw [Complex.ofReal_re,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  simp only [id_eq,Function.comp_apply,ρ,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  ring


lemma ρ_ratio : Tendsto (fun t => X.ρ t / t^2) atTop (𝓝 1) := by
  have hh := (X.ρ_asym.div_atTop tendsto_id).add_const (1:ℝ)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [id_eq]
  field_simp
  ring

lemma α_ratio : Tendsto (fun t => Complex.normSq (X.α t) / t^2) atTop (𝓝 1) := by
  have hh := X.ρ_ratio.add (((Complex.continuous_normSq.tendsto _).comp X.β_lim).div_atTop
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)))
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards with t
  simp only [Function.comp_apply,ρ]
  ring

lemma r_ratio : Tendsto (fun t => X.r t / t) atTop (𝓝 1) := by
  have hh := X.ρ_ratio.sqrt
  rw [Real.sqrt_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Real.sqrt_div (X.ρ_pos ht).le,Real.sqrt_sq ht]
  rfl

lemma r_asym : Tendsto (fun t => X.r t - t) atTop (𝓝 X.u) := by
  have hh := X.ρ_asym.div (X.r_ratio.add_const 1) (by norm_num)
  rw [show 2*X.u/(1+1) = X.u by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Pi.div_apply]
  rw [← X.r_sq ht.le]
  have hr := X.r_pos ht.le
  field_simp
  ring

def slope (s : ℝ) := X.P s / X.r s

lemma slope_tends : Tendsto X.slope atTop (𝓝 1) := by
  have ht := (X.P_asym.div_atTop tendsto_id).add_const (1:ℝ)
  rw [zero_add] at ht
  have hh := ht.div X.r_ratio one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  have hr := X.r_pos ht'.le
  simp only [id_eq,slope,Pi.div_apply]
  field_simp
  ring


variable {s : ℝ}

lemma slope_cont : ContinuousOn X.slope (Ici 0) :=
  X.continuousOn_P.div X.continuousOn_r (fun _ hs => (X.r_pos hs).ne')

lemma r_diff (hs : 0 < s) (hn : s ∉ X.cuts) :
    HasDerivAt X.r (X.slope s) s := by
  refine ((X.hasDerivAt_ρ hs hn).sqrt (X.ρ_pos hs.le).ne').congr_deriv ?_
  rw [slope,r]
  field_simp

def bend (s : ℝ) :=
  (Complex.normSq (X.β₁ s * X.α s - X.β s * X.α₁ s) + X.j s * X.ρ s ^ 2) / X.r s ^ 3

lemma bend_nonneg (hs : 0 ≤ s) : 0 ≤ X.bend s :=
  div_nonneg (add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (X.hj0 s hs) (sq_nonneg _)))
    (pow_nonneg (X.r_pos hs).le _)

lemma slope_diff (hs : 0 < s) (hn : s ∉ X.cuts) :
    HasDerivAt X.slope (-X.bend s) s := by
  obtain ⟨_,_,_,_,_,him⟩ := X.second_off hs hn
  have he := ShearRay.key_shear (X.α s) (X.α₁ s) (X.β s) (X.β₁ s)
  have hp : X.P s ^ 2 = Complex.normSq (X.W s) := by
    unfold P W
    rw [Complex.normSq_apply,him]
    ring
  have hr := X.r_pos hs.le
  refine ((X.hasDerivAt_P hs hn).div (X.r_diff hs hn) hr.ne').congr_deriv ?_
  change Complex.normSq (X.W s) -
    (Complex.normSq (X.α₁ s) - Complex.normSq (X.β₁ s)) * X.ρ s = _ at he
  rw [bend,slope,← he,← hp,← X.r_sq hs.le]
  field_simp
  ring

lemma slope_ge (hs : 0 ≤ s) : 1 ≤ X.slope s := by
  refine le_of_tendsto X.slope_tends ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact finite_nonincreasing X.finite ht
    (X.slope_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)))
    (f := fun t => -X.bend t) (fun _ hh => X.slope_diff (hs.trans_lt hh.1))
    (fun _ hh _ => neg_nonpos.mpr (X.bend_nonneg (hs.trans hh.1.le)))

lemma tangent (hs : 0 ≤ s) : X.r s ≤ s + X.u := by
  have he : X.r s - s ≤ X.u := by
    refine ge_of_tendsto X.r_asym ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    have h := finite_nonincreasing X.finite ht
      (g := fun x => x - X.r x) (f := fun x => 1-X.slope x)
      (continuousOn_id.sub
        (X.continuousOn_r.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))))
      (fun x hh hn => (hasDerivAt_id' x).sub (X.r_diff (hs.trans_lt hh.1) hn))
      (fun _ hh _ => sub_nonpos.mpr (X.slope_ge (hs.trans hh.1.le)))
    linarith
  linarith

lemma u_pos : 0 < X.u := by linarith [X.tangent le_rfl,X.r_pos le_rfl]

end D3Ray

end RN


end

end NullPenrose.ShearedFit
