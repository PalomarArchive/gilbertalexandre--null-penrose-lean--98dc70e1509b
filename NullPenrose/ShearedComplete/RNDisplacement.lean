module

public import NullPenrose.ShearedComplete.RNBoundary
public import NullPenrose.Characteristic.ShearTrace

/-!
# The propagated displacement in the physical orthonormal coframe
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


lemma P_deriv {M : ℝ → M2} {I : ℝ → Plane} {D : M2} {d : Plane} {s : ℝ}
    (hm : ∀ i j, HasDerivAt (fun t => M t i j) (D i j) s)
    (hi : ∀ i, HasDerivAt (fun t => I t i) (d i) s) (i : Fin 2) :
    HasDerivAt (fun t => P (M t) (I t) i)
      (P D (I s) i + P (M s) d i) s := by
  fin_cases i
  · refine (((hm 1 1).mul (hi 0)).sub ((hm 1 0).mul (hi 1))).congr_deriv ?_
    simp [P]
    ring
  · refine (((hm 0 0).mul (hi 1)).sub ((hm 0 1).mul (hi 0))).congr_deriv ?_
    simp [P]
    ring

namespace Beam

variable (N : Beam) {s : ℝ}

def A (s : ℝ) := N.X.A s
def Y (s : ℝ) : Plane := N.d • N.IX s
def Uvec (s : ℝ) : Plane := displacement (N.M s) (N.Y s)
def Xvec (s : ℝ) : Plane := ![N.d * N.κ s, 0]
def Vvec (s : ℝ) : Plane := N.A s *ᵥ N.Uvec s
def target (s : ℝ) : Plane := (1/2:ℝ) • N.Xvec s - N.Vvec s

lemma A_symm (hs : 0 < s) (hn : s ∉ N.X.cuts) : (N.A s).IsSymm := by
  obtain ⟨_,_,_,_,_,hc⟩ := N.X.second_off hs hn
  have h := product_twist (N.X.α s) (N.X.β s) (N.X.α₁ s) (N.X.β₁ s)
  rw [hc, mul_zero, sub_eq_zero] at h
  have he : N.A s 1 0 = N.A s 0 1 := by
    rw [A,D3Ray.A,Matrix.smul_apply,Matrix.smul_apply,D3Ray.Dm,D3Ray.M,h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [he]

lemma A_trace (s : ℝ) : (N.A s).trace = 2 * N.X.P s / N.ρ s := N.X.trace s

lemma A_velocity (hs : 0 ≤ s) : N.A s * N.M s = N.Dm s := N.X.velocity hs

lemma A_det (hs : 0 ≤ s) : (N.A s).det * N.ρ s = (N.Dm s).det := by
  rw [← N.M_det,← Matrix.det_mul,N.A_velocity hs]

lemma Y_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (i : Fin 2) :
    HasDerivAt (fun t => N.Y t i) ((N.d * N.κ s) * N.M s 0 i) s := by
  refine ((N.IX_diff hs hn i).const_mul N.d).congr_deriv ?_
  rw [srcX,mul_assoc]

lemma P_input (s : ℝ) :
    P (N.M s) (fun i => (N.d * N.κ s) * N.M s 0 i) = N.ρ s • N.Xvec s := by
  ext i
  fin_cases i <;> simp [P,Xvec,← N.M_det,det_fin_two] <;> ring


lemma Uvec_eq (s : ℝ) : N.Uvec s = (1/N.ρ s) • P (N.M s) (N.Y s) := by
  rw [Uvec,displacement,N.M_det]

lemma Uvec_P (hs : 0 ≤ s) : P (N.M s) (N.Y s) = N.ρ s • N.Uvec s := by
  rw [N.Uvec_eq,smul_smul,mul_one_div,div_self (N.ρ_pos hs).ne',one_smul]

lemma Uvec_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (i : Fin 2) :
    HasDerivAt (fun t => N.Uvec t i) (N.Xvec s i - N.Vvec s i) s := by
  have hp := (N.ρ_pos hs.le).ne'
  have hρ : HasDerivAt N.ρ (2 * N.X.P s) s := N.X.hasDerivAt_ρ hs hn
  simp_rw [N.Uvec_eq,Pi.smul_apply,smul_eq_mul]
  refine (((hasDerivAt_const _ (1:ℝ)).div hρ hp).mul
    (P_deriv (N.M_diff hs hn) (N.Y_diff hs hn) i)).congr_deriv ?_
  rw [← N.A_velocity hs.le,Optics.p_deriv_algebra (N.A_symm hs hn),N.P_input,N.Uvec_P hs.le,
    N.A_trace,Matrix.mulVec_smul]
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.div_apply,smul_eq_mul,Vvec]
  field_simp
  ring

lemma moment_first (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    N.d * wedge (N.IX s) (N.Dm s 1) =
      2*N.X.P s * N.Uvec s 0 - N.ρ s * N.Vvec s 0 := by
  have he : N.d * wedge (N.IX s) (N.Dm s 1) = P (N.Dm s) (N.Y s) 0 := by
    simp [P,Y,wedge]
    ring
  rw [he,← N.A_velocity hs.le,Optics.p_deriv_algebra (N.A_symm hs hn),N.Uvec_P hs.le,
    N.A_trace,Matrix.mulVec_smul]
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Vvec]
  field_simp [(N.ρ_pos hs.le).ne']


lemma Vvec_norm (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    N.ρ s * sq (N.Vvec s) = 2*N.X.P s * (N.Uvec s ⬝ᵥ N.Vvec s) -
      (N.Dm s).det * sq (N.Uvec s) := by
  have hq : ∀ v : Plane, sq v = v ⬝ᵥ v := by
    intro v
    simp [sq,dotProduct,Fin.sum_univ_two,pow_two]
  rw [hq,hq, Vvec,Optics.symm_dot (N.A_symm hs hn), Optics.characteristic,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,N.A_trace,
    ← N.A_det hs.le]
  field_simp [(N.ρ_pos hs.le).ne']

def areaCurrent (s : ℝ) := N.X.P s * sq (N.Uvec s)

lemma area_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt N.areaCurrent
      (N.impact s - N.ρ s * sq (N.target s) - N.ρ s * N.j s * sq (N.Uvec s)) s := by
  have h₀ := N.Uvec_diff hs hn 0
  have h₁ := N.Uvec_diff hs hn 1
  refine ((N.P_diff hs hn).mul ((h₀.pow 2).add (h₁.pow 2))).congr_deriv ?_
  have hv := N.Vvec_norm hs hn
  simp only [Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,impact,target,
    Xvec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,sq,y,dotProduct,Fin.sum_univ_two] at hv ⊢
  linear_combination hv - N.d*N.κ s * N.moment_first hs hn

lemma Uvec_zero : N.Uvec 0 = 0 := by
  ext i
  fin_cases i <;> simp [N.Uvec_eq,P,Y,IX]

lemma Uvec_cont (i : Fin 2) : ContinuousOn (fun t => N.Uvec t i) (Ici 0) := by
  have h₀ := N.IX_cont 0
  have h₁ := N.IX_cont 1
  have hd : ContinuousOn (fun t => 1/N.ρ t) (Ici 0) :=
    continuousOn_const.div N.ρ_cont (fun _ hs => (N.ρ_pos hs).ne')
  have hm := N.M_cont
  fin_cases i <;> simp only [N.Uvec_eq,Pi.smul_apply,smul_eq_mul,P,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,Fin.zero_eta,Fin.mk_one,Y] <;> fun_prop

lemma area_cont : ContinuousOn N.areaCurrent (Ici 0) :=
  N.X.continuousOn_P.mul (((N.Uvec_cont 0).pow 2).add ((N.Uvec_cont 1).pow 2))

lemma area_zero : N.areaCurrent 0 = 0 := by simp [areaCurrent,N.Uvec_zero,sq]


lemma P_tends {Z : ℝ → Plane} {z : Plane}
    (hz : ∀ i, Tendsto (fun s => Z s i) atTop (𝓝 (z i))) (i : Fin 2) :
    Tendsto (fun s => P (N.M s) (Z s) i / s) atTop (𝓝 (z i)) := by
  fin_cases i
  · have h := ((N.X.M_ratio 1 1).mul (hz 0)).sub ((N.X.M_ratio 1 0).mul (hz 1))
    simp only [Matrix.one_apply,one_ne_zero,↓reduceIte,one_mul,zero_mul,sub_zero] at h
    refine h.congr' ?_
    filter_upwards with s
    simp [P,M]
    ring
  · have h := ((N.X.M_ratio 0 0).mul (hz 1)).sub ((N.X.M_ratio 0 1).mul (hz 0))
    simp only [Matrix.one_apply,zero_ne_one,↓reduceIte,one_mul,zero_mul,sub_zero] at h
    refine h.congr' ?_
    filter_upwards with s
    simp [P,M]
    ring

lemma Y_tends (i : Fin 2) :
    Tendsto (fun s => N.Y s i) atTop (𝓝 (N.d * N.TX i)) :=
  (N.IX_tends i).const_mul _

lemma scaled_U_tends (i : Fin 2) :
    Tendsto (fun s => s*N.Uvec s i) atTop (𝓝 (N.d * N.TX i)) := by
  have h := (N.P_tends (Z := N.Y) (z := fun j => N.d*N.TX j) N.Y_tends i).div
    N.X.ρ_ratio one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Pi.div_apply,N.Uvec_eq,Pi.smul_apply,smul_eq_mul,ρ]
  field_simp

lemma Uvec_tends (i : Fin 2) :
    Tendsto (fun s => N.Uvec s i) atTop (𝓝 0) := by
  refine ((N.scaled_U_tends i).div_atTop tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [id_eq]
  field_simp

lemma area_tends : Tendsto N.areaCurrent atTop (𝓝 0) := by
  have hp := (N.X.P_asym.div_atTop tendsto_id).add_const 1
  have h := hp.mul (((N.scaled_U_tends 0).mul (N.Uvec_tends 0)).add
    ((N.scaled_U_tends 1).mul (N.Uvec_tends 1)))
  rw [mul_zero,mul_zero,add_zero,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [areaCurrent,sq,id_eq]
  field_simp
  ring

end Beam

end RN


end

end NullPenrose.ShearedFit
