module

public import NullPenrose.ShearedComplete.RNBracket

/-!
# Cancellation of the divergent radial boundary terms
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


namespace Beam

variable (N : Beam) {s : ℝ}

lemma F_decay :
    Tendsto (fun s => (1-N.F s)*s) atTop (𝓝 N.mass) := by
  simpa [F,y,mass] using N.h.tends_f_lin 0

lemma first_tends :
    Tendsto (fun s => N.first s - s) atTop (𝓝 (N.u - 3*N.mass/2)) := by
  have hf : Tendsto N.F atTop (𝓝 1) := N.h.tends_f
  have ht := ((hf.mul N.X.P_asym).sub N.F_decay).sub (N.F₁_area.div_const 2)
  rw [one_mul,show N.X.u-N.mass-N.mass/2 = N.u-3*N.mass/2 by rw [u];ring] at ht
  refine ht.congr' ?_
  filter_upwards with s
  rw [first]
  ring

lemma bracket_tends :
    Tendsto (fun s => N.bracket s + s) atTop
      (𝓝 (-2*N.u + N.mass + N.c + wedge N.Cx ((1:M2) 1))) := by
  have h₁ : Tendsto (fun s => N.κ s * s) atTop (𝓝 0) := by
    simpa [κ,y] using N.h.tends_kl 0
  have hm : ∀ i, Tendsto (fun s => ((1/s) • N.M s 1) i) atTop (𝓝 ((1:M2) 1 i)) := by
    intro i
    simpa [M,div_eq_mul_inv,mul_comm] using N.X.M_ratio 1 i
  have h₂ := wedge_tends N.IX_tends (Y := fun s => (1/s) • N.M s 1)
    (y := (1:M2) 1) hm
  have h₃ := wedge_tends (X := fun _ => N.Cx) (x := N.Cx) (fun _ => tendsto_const_nhds)
    (Y := fun s => (1/s) • N.M s 1) (y := (1:M2) 1) hm
  have hf : Tendsto N.F atTop (𝓝 1) := N.h.tends_f
  have h₄ := N.F_decay.add (hf.mul N.G_offset)
  have h₆ := wedge_tends (N.B_tends 0) N.Cy_tends
  have ht := ((((h₁.const_mul (-N.y)).mul h₂).add
    ((hf.mul N.s_over_G).mul h₃)).add h₄).add h₆
  rw [show wedge ((0:M2) 0) N.Cylim = 0 by simp [wedge],
    mul_zero,zero_mul,zero_add,one_mul,one_mul,one_mul,add_zero,
    show wedge N.Cx ((1:M2) 1) + (N.mass + (N.c - 2*N.u)) =
      -2*N.u + N.mass + N.c + wedge N.Cx ((1:M2) 1) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hg := N.G_pos ht.le
  rw [bracket,wscale_right,wscale_right,← wedge_det,N.M_det]
  field_simp
  ring

def adjusted := wedge N.TX (N.H 1) + wedge (N.H 0) N.TY + wedge N.Cx N.TY

lemma adjustment_tends : Tendsto N.adjustment atTop (𝓝 N.adjusted) :=
  ((wedge_tends N.IX_tends (Y := fun _ => N.H 1) (fun _ => tendsto_const_nhds)).add
    (wedge_tends (X := fun _ => N.H 0) (fun _ => tendsto_const_nhds) N.IY_tends)).add
      (wedge_tends (X := fun _ => N.Cx) (fun _ => tendsto_const_nhds) N.IY_tends)

lemma moment_identity :
    wedge N.Cx ((1:M2) 1) - N.adjusted + N.moment.det / N.L =
      -2 * (plus N.H).re + N.L * N.H.det := by
  have hl := N.L_pos
  simp [adjusted,wedge,Cx,moment,det_fin_two,Tm,plus]
  field_simp
  ring


def loss := Complex.normSq (minus N.moment) / N.L

def operatorFar :=
  (1-N.θ.val^2)*N.a/2 - N.u + (N.c-N.a+N.L*N.H.det) -
    2*(plus N.H).re + N.loss +
    (N.c-N.u+N.mass/2)*Complex.normSq N.ζ + 2 * pair N.ζ N.PCfar

lemma loss_nonneg : 0 ≤ N.loss := div_nonneg (Complex.normSq_nonneg _) N.L_pos.le

lemma operator_tends : Tendsto N.operator atTop (𝓝 N.operatorFar) := by
  have he : N.u-3*N.mass/2 + (-2*N.u + N.mass + N.c + wedge N.Cx ((1:M2) 1)) -
      N.adjusted + N.opticalEnd = N.operatorFar := by
    have hm := N.moment_identity
    rw [Matrix2x2.det_eq, sub_div,← show N.ζ = plus N.moment by rfl] at hm
    unfold operatorFar opticalEnd loss mass mass2
    linear_combination hm
  rw [← he]
  refine (((N.first_tends.add N.bracket_tends).sub N.adjustment_tends).add
    N.concomitant_tends).congr' ?_
  filter_upwards with s
  unfold operator
  ring

end Beam

end RN


end

end NullPenrose.ShearedFit
