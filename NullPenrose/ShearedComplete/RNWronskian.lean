module

public import NullPenrose.ShearedComplete.RNPrimitive

/-!
# The charged Jacobi concomitant and its zero-boundary primitive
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


open NullPenrose.GeneralCoframeReduction (plus_ofPM minus_ofPM)
open NullPenrose.NonzeroImpactRay (plus_eq minus_eq minus_sub' hasDerivAt_ofPM)

lemma plus_diff {M : ℝ → M2} {D : M2} {s : ℝ}
    (hd : ∀ i j, HasDerivAt (fun t => M t i j) (D i j) s) :
    HasDerivAt (fun t => plus (M t)) (plus D) s := by
  simp_rw [plus_eq]
  exact (((hd 0 0).fun_add (hd 1 1)).div_const 2).ofReal_comp.add
    ((((hd 1 0).fun_sub (hd 0 1)).div_const 2).ofReal_comp.mul_const _)

lemma minus_diff {M : ℝ → M2} {D : M2} {s : ℝ}
    (hd : ∀ i j, HasDerivAt (fun t => M t i j) (D i j) s) :
    HasDerivAt (fun t => minus (M t)) (minus D) s := by
  simp_rw [minus_eq]
  exact (((hd 0 0).fun_sub (hd 1 1)).div_const 2).ofReal_comp.add
    ((((hd 1 0).fun_add (hd 0 1)).div_const 2).ofReal_comp.mul_const _)

namespace Beam

variable (N : Beam) {s : ℝ}

lemma M_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (i j : Fin 2) :
    HasDerivAt (fun t => N.M t i j) (N.Dm s i j) s :=
  hasDerivAt_ofPM (N.X.hα s hs hn) (N.X.hβ s hs hn) _ _

lemma M_det (s : ℝ) : (N.M s).det = N.ρ s := N.X.M_det s

lemma P_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt N.X.P ((N.Dm s).det - N.j s * N.ρ s) s := by
  rw [Matrix2x2.det_eq, Dm, D3Ray.Dm, plus_ofPM,minus_ofPM]
  exact N.X.hasDerivAt_P hs hn

lemma L_pos : 0 < N.L := N.h.L_pos
lemma F_pos (hs : 0 < s) : 0 < N.F s := RN.f_pos _ N.h.ha (N.h.gt hs)
lemma G_pos (hs : 0 ≤ s) : 0 < N.G s := N.h.g_pos hs
lemma ρ_pos (hs : 0 ≤ s) : 0 < N.ρ s := N.X.ρ_pos hs

lemma weight_pos (hs : 0 < s) : 0 < N.weight s :=
  div_pos (N.F_pos hs) (pow_pos (N.G_pos hs.le) _)


lemma F_cont : ContinuousOn N.F (Ici 0) :=
  fun _ hs => (N.h.f_diff hs).continuousAt.continuousWithinAt

lemma F₁_cont : ContinuousOn N.F₁ (Ici 0) :=
  fun _ hs => (N.h.f'_diff hs).continuousAt.continuousWithinAt

lemma G₁_cont : ContinuousOn N.G₁ (Ici 0) :=
  fun _ hs => (N.h.g'_diff hs).continuousAt.continuousWithinAt

lemma F₁_eq (s : ℝ) : N.F₁ s = N.κ s * N.G s := rfl

lemma F_diff (hs : 0 ≤ s) : HasDerivAt N.F (N.F₁ s) s := N.h.f_diff hs
lemma G_diff (hs : 0 ≤ s) : HasDerivAt N.G (N.G₁ s) s := N.h.g_diff hs
lemma F₁_diff (hs : 0 ≤ s) : HasDerivAt N.F₁ (N.F₂ s) s := N.h.f'_diff hs
lemma G₁_diff (hs : 0 ≤ s) : HasDerivAt N.G₁ (N.Λ s * N.G s) s := N.h.g'_diff hs
lemma l_diff (hs : 0 ≤ s) : HasDerivAt N.l (N.weight s) s := N.h.l_diff hs

lemma K_eq (s : ℝ) : N.K s = N.κ s + 2 * N.Λ s * N.G s * N.l s := by
  simp only [K,KY,hY,κ,Λ,G,l,lamY]
  ring

def Cm (s : ℝ) : M2 := Matrix.of ![N.Cx, N.Cy s]
def Im (s : ℝ) : M2 := Matrix.of ![N.IX s, N.IY s]

def Φ (s : ℝ) : M2 :=
  N.G s • N.Dm s - N.G₁ s • N.M s + N.Cm s

def B (s : ℝ) : M2 :=
  (N.F s / N.G s) • N.M s - N.Im s + N.l s • N.Cm s

def PC (s : ℝ) : ℂ := plus (N.Φ s) - N.ζ / N.L
def Z (s : ℝ) : ℂ := minus (N.Φ s)
def h₀ (s : ℝ) : ℂ := -plus (N.B s) + N.l s * (N.ζ / N.L)

lemma Cm_cont (i j : Fin 2) : ContinuousOn (fun s => N.Cm s i j) (Ici 0) := by
  fin_cases i
  · exact continuousOn_const
  · exact N.Cy_cont _

lemma Im_cont (i j : Fin 2) : ContinuousOn (fun s => N.Im s i j) (Ici 0) := by
  fin_cases i
  · exact N.IX_cont _
  · exact N.IY_cont _

lemma B_cont (i j : Fin 2) : ContinuousOn (fun s => N.B s i j) (Ici 0) :=
  ((((N.F_cont.div N.G_cont fun _ hs => (N.G_pos hs).ne').mul
    (N.M_cont i j)).sub (N.Im_cont i j))).add (N.l_cont.mul (N.Cm_cont i j))

lemma B_zero : N.B 0 = 0 := by
  have hl : N.l 0 = 0 := N.h.l_zero
  have hf : N.F 0 = 0 := N.h.horizon
  ext i j
  fin_cases i <;> simp [B,hl,hf,Im,IX,IY]


def srcM (s : ℝ) : M2 := Matrix.of ![fun i => N.srcX i s, fun i => N.srcY i s]
def srcC (s : ℝ) : M2 := Matrix.of ![(0:Plane), fun i => N.srcB i s]

lemma Im_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (i j : Fin 2) :
    HasDerivAt (fun t => N.Im t i j) (N.srcM s i j) s := by
  fin_cases i
  · exact N.IX_diff hs hn _
  · exact N.IY_diff hs hn _

lemma Cm_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (i j : Fin 2) :
    HasDerivAt (fun t => N.Cm t i j) (N.srcC s i j) s := by
  fin_cases i
  · exact hasDerivAt_const s (N.Cx j)
  · exact N.Cy_diff hs hn _

lemma srcM_eq (s : ℝ) (i j : Fin 2) :
    N.srcM s i j = N.κ s * N.M s i j + N.l s * N.srcC s i j := by
  fin_cases i <;> simp [srcM,srcC,srcX,srcY,srcB,N.K_eq]
  ring

lemma B_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (i j : Fin 2) :
    HasDerivAt (fun t => N.B t i j) ((N.weight s • N.Φ s) i j) s := by
  have hg := (N.G_pos hs.le).ne'
  have hr := (N.F_diff hs.le).div (N.G_diff hs.le) hg
  refine ((((hr.mul (N.M_diff hs hn i j)).sub
    (N.Im_diff hs hn i j)).add ((N.l_diff hs.le).mul (N.Cm_diff hs hn i j)))).congr_deriv ?_
  simp only [Pi.div_apply,Φ,weight,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
    Matrix.sub_apply,N.srcM_eq,N.F₁_eq]
  field_simp
  ring

lemma h₀_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt N.h₀ (-(N.weight s : ℂ) * N.PC s) s := by
  refine (((plus_diff (N.B_diff hs hn)).neg).add
    ((N.l_diff hs.le).ofReal_comp.mul_const _)).congr_deriv ?_
  rw [plus_smul,PC]
  ring

lemma h₀_zero : N.h₀ 0 = 0 := by
  have hl : N.l 0 = 0 := N.h.l_zero
  simp [h₀, N.B_zero,hl,plus]
  exact Complex.ext (by simp) (by simp)

lemma h₀_cont : ContinuousOn N.h₀ (Ici 0) :=
  (NonzeroImpactRay.cont_plusOf N.B_cont).neg.add
    ((Complex.continuous_ofReal.comp_continuousOn N.l_cont).mul continuousOn_const)

lemma PC_eq (s : ℝ) :
    N.PC s = N.G s * N.X.α₁ s - N.G₁ s * N.X.α s +
      plus (N.Cm s) - N.ζ / N.L := by
  rw [PC,Φ,plus_add,plus_sub,plus_smul,plus_smul,M,Dm,D3Ray.M,D3Ray.Dm,plus_ofPM,plus_ofPM]

lemma PC_cont : ContinuousOn N.PC (Icc 0 N.T) := by
  simp_rw [funext N.PC_eq]
  have hg := Complex.continuous_ofReal.comp_continuousOn N.G_cont
  have hg' := Complex.continuous_ofReal.comp_continuousOn N.G₁_cont
  exact ((((hg.mono Icc_subset_Ici_self).mul N.X.hα₁c).sub
    ((hg'.mul N.X.continuousOn_α).mono Icc_subset_Ici_self)).add
      ((NonzeroImpactRay.cont_plusOf N.Cm_cont).mono Icc_subset_Ici_self)).sub continuousOn_const

end Beam

end RN


end

end NullPenrose.ShearedFit
