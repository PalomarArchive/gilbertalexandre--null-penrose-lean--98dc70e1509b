module

public import NullPenrose.ShearedComplete.RNLimits

/-!
# Integrated affine moments of the charged exterior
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

/-- The affine Wronskian at radius `s+u`. -/
def slope (θ : Voltage) (a y u s : ℝ) := gY θ a y s - g'Y θ a y s * (s+u)

def tracePrimitive (θ : Voltage) (a y u s : ℝ) :=
  2 * (fY θ a y s / gY θ a y s * (s+u) - lY θ a y s * slope θ a y u s)

def xPrimitive (θ : Voltage) (a y u s : ℝ) :=
  (gY θ a y s-s)^2 - 2*u*(gY θ a y s-s) + y*fY θ a y s + 2*a*u - a^2

def shiftedK (θ : Voltage) (a y u s : ℝ) := kY θ a y s * (s+u)
def shiftedY (θ : Voltage) (a y u s : ℝ) := KY θ a y s * (s+u)

namespace Sub

variable (h : Sub θ a y) (u : ℝ)
include h

lemma slope_diff (hs : 0 ≤ s) :
    HasDerivAt (slope θ a y u) (-(lamY θ a y s * gY θ a y s * (s+u))) s := by
  refine ((h.g_diff hs).sub ((h.g'_diff hs).mul
    ((hasDerivAt_id' s).add_const u))).congr_deriv ?_
  ring

lemma ratio_diff (hs : 0 ≤ s) :
    HasDerivAt (fun t => fY θ a y t / gY θ a y t)
      (kY θ a y s - fY θ a y s / gY θ a y s^2 * g'Y θ a y s) s := by
  refine ((h.f_diff hs).div (h.g_diff hs) (h.g_pos hs).ne').congr_deriv ?_
  rw [f'Y]
  field_simp [(h.g_pos hs).ne']

lemma trace_diff (hs : 0 ≤ s) :
    HasDerivAt (tracePrimitive θ a y u) (shiftedK θ a y u s + shiftedY θ a y u s) s := by
  refine ((((h.ratio_diff hs).mul ((hasDerivAt_id' s).add_const u)).sub
    ((h.l_diff hs).mul (h.slope_diff u hs))).const_mul 2).congr_deriv ?_
  simp only [slope,shiftedK,shiftedY,KY,hY,lamY]
  field_simp [(h.g_pos hs).ne']
  ring

lemma x_diff (hs : 0 ≤ s) :
    HasDerivAt (xPrimitive θ a y u) (y * shiftedK θ a y u s) s := by
  have hg := (h.g_diff hs).sub (hasDerivAt_id' s)
  refine (((((hg.pow 2).sub (hg.const_mul (2*u))).add
    ((h.f_diff hs).const_mul y)).add_const (2*a*u)).sub_const (a^2)).congr_deriv ?_
  simp only [Pi.sub_apply,f'Y,g'Y,shiftedK]
  ring

lemma k_cont : ContinuousOn (kY θ a y) (Ici 0) :=
  fun _ ht => (h.k_diff_s ht).continuousAt.continuousWithinAt

lemma K_cont : ContinuousOn (KY θ a y) (Ici 0) := by
  intro t ht
  have hv := (h.smooth_hY ht).comp t
    (show ContDiffAt ℝ 2 (fun z : ℝ => (a,y,z)) t by fun_prop)
  exact (h.k_cont t ht).add (continuousWithinAt_const.mul hv.continuousAt.continuousWithinAt)

lemma shiftK_cont : ContinuousOn (shiftedK θ a y u) (Ici 0) :=
  h.k_cont.mul (continuousOn_id.add continuousOn_const)

lemma shiftY_cont : ContinuousOn (shiftedY θ a y u) (Ici 0) :=
  h.K_cont.mul (continuousOn_id.add continuousOn_const)

lemma sum_eq (hs : 0 ≤ s) :
    (∫ t in (0:ℝ)..s, shiftedK θ a y u t) + (∫ t in (0:ℝ)..s, shiftedY θ a y u t) =
      tracePrimitive θ a y u s := by
  have hi := ((h.shiftK_cont u).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hs
  have hj := ((h.shiftY_cont u).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hs
  rw [← intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t (ht : t ∈ uIcc 0 s) => h.trace_diff u ((uIcc_of_le hs ▸ ht : t ∈ Icc 0 s).1))
      (hi.add hj)]
  simp [tracePrimitive,h.horizon,h.l_zero]

lemma x_eq (hs : 0 ≤ s) :
    y * (∫ t in (0:ℝ)..s, shiftedK θ a y u t) = xPrimitive θ a y u s := by
  have hi := ((h.shiftK_cont u).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hs
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t (ht : t ∈ uIcc 0 s) => h.x_diff u ((uIcc_of_le hs ▸ ht : t ∈ Icc 0 s).1))
      (hi.const_mul _)]
  simp [xPrimitive,h.horizon,h.g_initial]
  ring

lemma k_eq (hs : 0 ≤ s) :
    y * (∫ t in (0:ℝ)..s, kY θ a y t) = 2 * (a-(gY θ a y s-s)) := by
  have hi := (h.k_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hs
  have h' (t : ℝ) (ht : t ∈ uIcc 0 s) :
      HasDerivAt (fun z => 2*(z-gY θ a y z)) (y * kY θ a y t) t := by
    rw [uIcc_of_le hs] at ht
    refine (((hasDerivAt_id' t).sub (h.g_diff ht.1)).const_mul 2).congr_deriv ?_
    unfold g'Y
    ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hi.const_mul _),h.g_initial]
  ring

end Sub

namespace Sub

variable (h : Sub θ a y) (u : ℝ)
include h

lemma tends_sum :
    Tendsto (fun s => (∫ t in (0:ℝ)..s, shiftedK θ a y u t) +
      (∫ t in (0:ℝ)..s, shiftedY θ a y u t)) atTop (𝓝 (2 + 2*Lker θ a y*(u-c θ a y))) := by
  have hv := ((h.tends_f.mul (h.tends_ratio_g u)).sub
    (h.tendsto_l.mul (h.tends_g_diff u))).const_mul 2
  rw [show 2 * ((1:ℝ)*1-Lker θ a y*(c θ a y-u)) = 2 + 2*Lker θ a y*(u-c θ a y) by ring] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [h.sum_eq u hs, tracePrimitive, slope,lY]
  ring

lemma tends_shiftK :
    Tendsto (fun s => ∫ t in (0:ℝ)..s, shiftedK θ a y u t) atTop (𝓝 (baseX θ a y u)) := by
  by_cases hy : y = 0
  · subst y
    have hχ : chi θ a 0 = Lker θ a 0 := by simpa using h.chi_jacobian
    have hc : c θ a 0 = a := by simp [c,delay_zero]
    have hv := (h.tends_sum u).div_const 2
    rw [show (2 + 2*Lker θ a 0*(u-c θ a 0))/2 = baseX θ a 0 u by rw [baseX,hχ,hc]; ring] at hv
    exact hv.congr fun s => by simp [shiftedY,KY,shiftedK]
  have hv := (((((h.tends_g_c.pow 2).sub (h.tends_g_c.const_mul (2*u))).add
    (h.tends_f.const_mul y)).add_const (2*a*u)).sub_const (a^2)).div_const y
  rw [show (c θ a y ^ 2 - 2*u*c θ a y + y*1 + 2*a*u - a^2)/y = baseX θ a y u by
    rw [div_eq_iff hy,baseX]
    linear_combination (a+c θ a y-2*u)/2 * chi_eq θ h.ha y] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  change xPrimitive θ a y u s / y = _
  rw [← h.x_eq u hs,mul_div_cancel_left₀ _ hy]

lemma tends_shiftY :
    Tendsto (fun s => ∫ t in (0:ℝ)..s, shiftedY θ a y u t) atTop (𝓝 (baseY θ a y u)) := by
  simpa [baseY] using (h.tends_sum u).sub (h.tends_shiftK u)

end Sub

lemma Sub.tends_dk (h : Sub θ a y) {d : ℝ} (hd : d^2 = y) :
    Tendsto (fun s => ∫ t in (0:ℝ)..s, d * kY θ a y t)
      atTop (𝓝 (d*chi θ a y)) := by
  by_cases hz : d = 0
  · simp [hz]
  have hv := ((tendsto_const_nhds (x := a)).sub h.tends_g_c).const_mul 2 |>.div_const d
  rw [← chi_eq θ h.ha] at hv
  rw [show y * chi θ a y / d = d * chi θ a y by rw [← hd]; field_simp] at hv
  subst y
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [intervalIntegral.integral_const_mul,← h.k_eq ht]
  field_simp

lemma Sub.tends_ux (h : Sub θ a y) (u : ℝ) :
    Tendsto (fun s => ∫ t in (0:ℝ)..s, 2*lamY θ a y t*gY θ a y t*(t+u)) atTop
      (𝓝 (2 * (slope θ a y u 0 - (c θ a y-u)))) := by
  have hv := ((tendsto_const_nhds (x := slope θ a y u 0)).sub
    (h.tends_g_diff u)).const_mul 2
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun s => -2 * slope θ a y u s) (2 * lamY θ a y s * gY θ a y s * (s+u)) s := by
    rw [uIcc_of_le ht] at hs
    refine ((h.slope_diff u hs.1).const_mul (-2)).congr_deriv ?_
    ring
  have hc : ContinuousOn (fun s => 2 * lamY θ a y s * gY θ a y s * (s+u)) (Ici 0) := by
    intro s hs
    have hr := (h.diff_R hs).continuousAt
    have hg := (h.g_diff hs).continuousAt
    have hp := h.pos hs
    refine ContinuousAt.continuousWithinAt ?_
    unfold lamY tidal
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)]
  rw [show gY θ a y t - g'Y θ a y t * (t+u) = slope θ a y u t from rfl]
  ring

end RN


end

end NullPenrose.ShearedFit
