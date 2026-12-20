module

public import NullPenrose.ShearedComplete.RNOptics

/-!
# Boundary values of the charged optical coefficients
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

variable {θ : Voltage} {a y s : ℝ}

namespace Sub

variable (h : Sub θ a y)
include h

lemma tends_inv : Tendsto (fun t => 1 / R θ a y t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop h.tendsto_R

lemma tends_D : Tendsto (fun t => D θ a y (R θ a y t)) atTop (𝓝 1) := by
  have hr : Tendsto (fun t => a / R θ a y t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.tendsto_R
  have hu := (barrier_cont θ).continuousAt.tendsto.comp hr
  simp_rw [D_eq h.range,speed]
  simpa [barrier] using (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul hu) : Tendsto (fun t => 1 - y / a^2 * barrier θ (a / R θ a y t))
      atTop (𝓝 (1-y/a^2*barrier θ 0))).sqrt

lemma tends_f : Tendsto (fY θ a y) atTop (𝓝 1) := by
  have hr : Tendsto (fun t => a / R θ a y t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.tendsto_R
  have hc : Continuous (factor θ) := by unfold factor; fun_prop
  simpa [factor,fY,f] using! hc.continuousAt.tendsto.comp hr

lemma tends_g : Tendsto (gY θ a y) atTop atTop :=
by
  refine tendsto_atTop_mono' _ ?_ (h.tendsto_R.atTop_mul_const (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [h.tends_D.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    eventually_ge_atTop 0] with t ht hs
  exact mul_le_mul_of_nonneg_left ht.le (h.pos hs).le

lemma tends_g_R : Tendsto (fun s => gY θ a y s - R θ a y s) atTop (𝓝 0) := by
  have hu := h.tends_g.atTop_add_atTop h.tendsto_R
  refine (show Tendsto (fun s => -(y*fY θ a y s)/(gY θ a y s + R θ a y s))
      atTop (𝓝 0) from ((tendsto_const_nhds.mul h.tends_f).neg).div_atTop hu).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [div_eq_iff (add_pos (h.g_pos ht) (h.pos ht)).ne']
  linarith [h.g_sq ht]

lemma tends_g_c : Tendsto (fun s => gY θ a y s - s) atTop (𝓝 (c θ a y)) := by
  simpa using h.tends_g_R.add h.tendsto_c

lemma tends_ratio (u : ℝ) :
    Tendsto (fun s => (s+u) / R θ a y s) atTop (𝓝 1) := by
  have hx := (tendsto_const_nhds (x := u)).sub h.tendsto_c
  have hv := tendsto_const_nhds (x := (1:ℝ)) (f := atTop) |>.add (hx.div_atTop h.tendsto_R)
  rw [add_zero] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  field_simp [(h.pos ht).ne']
  ring

lemma tends_ratio_g (u : ℝ) :
    Tendsto (fun s => (s+u) / gY θ a y s) atTop (𝓝 1) := by
  simp only [show gY θ a y = fun s => R θ a y s * D θ a y (R θ a y s) from rfl,
    ← div_div]
  simpa using! (h.tends_ratio u).div h.tends_D one_ne_zero

lemma tends_kR : Tendsto (fun t => kY θ a y t * R θ a y t ^ 3)
    atTop (𝓝 (mass2 θ a)) := by
  have hv := tendsto_const_nhds (x := mass2 θ a) |>.sub
    ((tendsto_const_nhds (x := 2*charge θ a ^ 2)).div_atTop h.tendsto_R)
  rw [sub_zero] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  unfold kY k
  field_simp [(h.pos ht).ne']

lemma tends_k : Tendsto (kY θ a y) atTop (𝓝 0) := by
  have hv := h.tends_kR.div_atTop ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp h.tendsto_R)
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Function.comp_apply]
  field_simp [(h.pos ht).ne']

lemma tends_kq (u : ℝ) :
    Tendsto (fun t => kY θ a y t * (t+u)^2) atTop (𝓝 0) := by
  have hv := ((h.tends_kR).mul ((h.tends_ratio u).pow 2)).div_atTop h.tendsto_R
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  field_simp [(h.pos ht).ne']

end Sub

namespace Sub

variable (h : Sub θ a y)
include h

lemma tends_kl (u : ℝ) :
    Tendsto (fun t => kY θ a y t * (t+u)) atTop (𝓝 0) := by
  have hv := ((h.tends_kR).mul (h.tends_ratio u)).div_atTop
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp h.tendsto_R)
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Function.comp_apply]
  field_simp [(h.pos ht).ne']

lemma tends_g' : Tendsto (g'Y θ a y) atTop (𝓝 1) := by
  have hv := (tendsto_const_nhds (x := (1:ℝ))).sub ((h.tends_k.const_mul y).div_const 2)
  simpa using! hv

lemma tends_g'_lin (u : ℝ) :
    Tendsto (fun s => g'Y θ a y s * (s+u) - s) atTop (𝓝 u) := by
  have hv := (tendsto_const_nhds (x := u)).sub (((h.tends_kl u).const_mul y).div_const 2)
  simp only [mul_zero,zero_div,sub_zero] at hv
  refine hv.congr fun t => ?_
  unfold g'Y
  ring

lemma tends_f_lin (u : ℝ) :
    Tendsto (fun s => (1 - fY θ a y s) * (s+u)) atTop (𝓝 (mass2 θ a)) := by
  have hv := ((tendsto_const_nhds (x := mass2 θ a)).sub
    ((tendsto_const_nhds (x := charge θ a ^ 2)).div_atTop h.tendsto_R)).mul (h.tends_ratio u)
  rw [sub_zero,mul_one] at hv
  refine hv.congr fun t => ?_
  rw [fY,f_expand]
  ring

lemma tends_f'_quad (u : ℝ) :
    Tendsto (fun s => f'Y θ a y s * (s+u)^2) atTop (𝓝 (mass2 θ a)) := by
  have hv := (h.tends_kR.mul h.tends_D).mul ((h.tends_ratio u).pow 2)
  rw [mul_one,one_pow,mul_one] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  unfold f'Y gY g
  field_simp [(h.pos ht).ne']

lemma tends_f'_g :
    Tendsto (fun s => f'Y θ a y s * gY θ a y s^2) atTop (𝓝 (mass2 θ a)) := by
  have hv := h.tends_kR.mul (h.tends_D.pow 3)
  rw [one_pow,mul_one] at hv
  refine hv.congr fun t => ?_
  unfold f'Y gY g
  ring

lemma tends_g_diff (u : ℝ) :
    Tendsto (fun s => gY θ a y s - g'Y θ a y s * (s+u)) atTop (𝓝 (c θ a y-u)) := by
  simpa using h.tends_g_c.sub (h.tends_g'_lin u)

end Sub

end RN


end

end NullPenrose.ShearedFit
