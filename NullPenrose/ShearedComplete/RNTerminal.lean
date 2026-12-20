module

public import NullPenrose.ShearedComplete.RNPicone

/-!
# Far limits of the charged Wronskian and optical boundary term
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


lemma plus_tends {M : ℝ → M2} {A : M2}
    (ht : ∀ i j, Tendsto (fun s => M s i j) atTop (𝓝 (A i j))) :
    Tendsto (fun s => plus (M s)) atTop (𝓝 (plus A)) := by
  simp_rw [NonzeroImpactRay.plus_eq]
  exact (((ht 0 0).add (ht 1 1)).div_const 2).ofReal.add
    ((((ht 1 0).sub (ht 0 1)).div_const 2).ofReal.mul_const _)

lemma minus_tends {M : ℝ → M2} {A : M2}
    (ht : ∀ i j, Tendsto (fun s => M s i j) atTop (𝓝 (A i j))) :
    Tendsto (fun s => minus (M s)) atTop (𝓝 (minus A)) := by
  simp_rw [NonzeroImpactRay.minus_eq]
  exact (((ht 0 0).sub (ht 1 1)).div_const 2).ofReal.add
    ((((ht 1 0).add (ht 0 1)).div_const 2).ofReal.mul_const _)

lemma pair_tends {f g : ℝ → ℂ} {a b : ℂ} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun s => pair (f s) (g s)) atTop (𝓝 (pair a b)) :=
  (Complex.continuous_re.tendsto _).comp
    (((Complex.continuous_conj.tendsto _).comp hf).mul hg)

namespace Beam

variable (N : Beam) {s : ℝ}

def Cfar : M2 := (1/N.L) • (N.Tm - 1)

def Φfar : M2 := N.c • (1:M2) - N.X.intercept + N.Cfar

lemma Cm_tends (i j : Fin 2) : Tendsto (fun s => N.Cm s i j) atTop (𝓝 (N.Cfar i j)) := by
  fin_cases i
  · simp [Cfar,Tm,Cm,Cx,div_eq_mul_inv,mul_comm]
  · simpa [Cfar,Tm,Cm,Cylim,div_eq_mul_inv,mul_comm] using N.Cy_tends j

lemma Im_tends (i j : Fin 2) : Tendsto (fun s => N.Im s i j) atTop (𝓝 (N.Tm i j)) := by
  fin_cases i
  · exact N.IX_tends j
  · exact N.IY_tends j

lemma s_over_G : Tendsto (fun s => s/N.G s) atTop (𝓝 1) := by
  simpa [G,y] using N.h.tends_ratio_g 0

lemma G_over_s : Tendsto (fun s => N.G s/s) atTop (𝓝 1) := by
  simpa using N.s_over_G.inv₀ one_ne_zero

lemma G_error : Tendsto (fun s => N.G s - N.G₁ s * s) atTop (𝓝 N.c) := by
  simpa [G,G₁,y,c] using N.h.tends_g_diff 0

lemma V_tends (i j : Fin 2) :
    Tendsto (fun s => N.F s / N.G s * N.M s i j) atTop (𝓝 ((1:M2) i j)) := by
  have h := (N.h.tends_f.mul N.s_over_G).mul (N.X.M_ratio i j)
  rw [one_mul,one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  change N.F s * (s/N.G s) * (N.M s i j / s) = _
  field_simp

lemma B_tends (i j : Fin 2) :
    Tendsto (fun s => N.B s i j) atTop (𝓝 ((0:M2) i j)) := by
  have hl : Tendsto N.l atTop (𝓝 N.L) := N.h.tendsto_l
  have he : (1:M2) i j - N.Tm i j + N.L * N.Cfar i j = (0:M2) i j := by
    rw [Cfar,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.zero_apply]
    field_simp [N.L_pos.ne']
    ring
  rw [← he]
  exact ((N.V_tends i j).sub (N.Im_tends i j)).add (hl.mul (N.Cm_tends i j))

lemma Φ_tends (i j : Fin 2) :
    Tendsto (fun s => N.Φ s i j) atTop (𝓝 (N.Φfar i j)) := by
  have hg : Tendsto N.G₁ atTop (𝓝 1) := N.h.tends_g'
  have h := ((((N.G_over_s.mul (N.X.Dm_asym i j)).add
    (N.G_error.mul_const ((1:M2) i j))).sub (hg.mul (N.X.M_asym i j))).add (N.Cm_tends i j))
  rw [mul_zero,zero_add,one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  simp only [Φ,Dm,M,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp
  ring

def PCfar : ℂ := ((N.c-N.u : ℝ) : ℂ) - plus N.H

lemma PC_tends : Tendsto N.PC atTop (𝓝 N.PCfar) := by
  have he : plus N.Φfar - N.ζ / N.L = N.PCfar := by
    rw [Φfar,plus_add,plus_sub,plus_smul,plus_one,D3Ray.intercept,
      GeneralCoframeReduction.plus_ofPM,Cfar,plus_smul,plus_sub,ζ,moment,
      plus_sub,plus_add,plus_smul,PCfar]
    rw [u]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr N.L_pos.ne']
    ring
  rw [← he]
  exact (plus_tends N.Φ_tends).sub_const _

lemma h₀_tends : Tendsto N.h₀ atTop (𝓝 N.ζ) := by
  have hl : Tendsto N.l atTop (𝓝 N.L) := N.h.tendsto_l
  have he : -plus (0:M2) + (N.L:ℂ) * (N.ζ/N.L) = N.ζ := by
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr N.L_pos.ne'),
      show plus (0:M2) = 0 by apply Complex.ext <;> simp [plus],neg_zero,zero_add]
  rw [← he]
  exact (plus_tends N.B_tends).neg.add (hl.ofReal.mul_const _)


def mass := mass2 N.θ N.a

lemma G_offset : Tendsto (fun s => s - N.ρ s * (N.G₁ s / N.G s)) atTop (𝓝 (N.c - 2*N.u)) := by
  have hg : Tendsto N.G₁ atTop (𝓝 1) := N.h.tends_g'
  have h := (N.s_over_G.mul N.G_error).sub
    ((N.X.ρ_asym.mul N.s_over_G).mul hg)
  rw [one_mul,mul_one,mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hpos := N.G_pos ht.le
  rw [ρ]
  field_simp
  ring

lemma F₁_area : Tendsto (fun s => N.ρ s * N.F₁ s) atTop (𝓝 N.mass) := by
  have hf : Tendsto (fun s => N.F₁ s * s^2) atTop (𝓝 N.mass) := by
    simpa [F₁,y,mass] using N.h.tends_f'_quad 0
  have h := N.X.ρ_ratio.mul hf
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [ρ]
  field_simp

lemma π₀_tends : Tendsto N.π₀ atTop (𝓝 N.ζ) := by
  have hh : Tendsto (fun s : ℝ => 1/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hα : Tendsto (fun t : ℝ => N.X.α t / (t:ℂ)) atTop (𝓝 1) := by
    have h := (hh.ofReal.mul N.X.α_lim).add_const 1
    rw [Complex.ofReal_zero,zero_mul,zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
    ring
  have h := (N.G_over_s.ofReal.mul N.h₀_tends).div hα one_ne_zero
  rw [Complex.ofReal_one,one_mul,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Pi.div_apply,π₀,v,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

lemma v_tends : Tendsto N.v atTop (𝓝 0) := by
  have ht : Tendsto (fun t => 1/N.G t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop N.h.tends_g
  have h := ht.ofReal.mul N.π₀_tends
  rw [Complex.ofReal_zero,zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [π₀,Complex.ofReal_div,Complex.ofReal_one]
  field_simp [Complex.ofReal_ne_zero.mpr (N.G_pos ht).ne']

lemma pflux_tends : Tendsto N.pflux atTop
    (𝓝 ((N.c-N.u+N.mass/2)*Complex.normSq N.ζ)) := by
  have hf : Tendsto N.F atTop (𝓝 1) := N.h.tends_f
  have ha := N.X.P_asym.add N.G_offset
  rw [show N.X.u + (N.c - 2*N.u) = N.c-N.u by rw [u]; ring] at ha
  have ht := (ha.add (N.F₁_area.div (hf.const_mul 2) (by norm_num))).mul
    (((Complex.continuous_normSq.tendsto _).comp N.π₀_tends).div hf one_ne_zero)
  rw [mul_one,div_one] at ht
  refine ht.congr' ?_
  filter_upwards with s
  rw [Pi.div_apply,Pi.div_apply,Function.comp_apply,π₀,normSq_real_mul,pflux,inverseWeight,shift]
  ring

lemma cross_tends : Tendsto N.cross atTop (𝓝 (-pair N.ζ N.PCfar)) := by
  have ht := (pair_tends N.h₀_tends N.PC_tends).neg.add
    (pair_tends (N.X.β_lim.mul N.v_tends) (minus_tends N.Φ_tends))
  simp only [mul_zero,show pair 0 (minus N.Φfar) = 0 by simp [pair],add_zero] at ht
  exact ht

lemma tune_tends : Tendsto N.tune atTop (𝓝 (Complex.normSq N.ζ / N.L)) := by
  have hl : Tendsto N.l atTop (𝓝 N.L) := N.h.tendsto_l
  have he : 2 * pair N.δ N.ζ - N.L * Complex.normSq N.δ = Complex.normSq N.ζ / N.L := by
    rw [δ,pair, map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.div_ofReal_re,
      GeneralCoframeReduction.re_conj_mul_self,Complex.normSq_div,Complex.normSq_ofReal]
    field_simp [N.L_pos.ne']
    ring
  rw [← he]
  exact ((pair_tends tendsto_const_nhds N.h₀_tends).const_mul 2).sub (hl.mul_const _)

def opticalEnd :=
  (N.c-N.u+N.mass/2)*Complex.normSq N.ζ +
    2 * pair N.ζ N.PCfar + Complex.normSq N.ζ / N.L

lemma concomitant_tends : Tendsto N.concomitant atTop (𝓝 N.opticalEnd) := by
  have h := (N.pflux_tends.sub (N.cross_tends.const_mul 2)).add N.tune_tends
  rw [mul_neg,sub_neg_eq_add] at h
  exact h

end Beam

end RN


end

end NullPenrose.ShearedFit
