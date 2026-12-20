module

public import NullPenrose.ShearedComplete.RNWeights

/-!
# Coupling the three angular moment terms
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

namespace Kernel

variable {θ : Voltage} {l C D : ℝ} (K : Kernel θ l C) (J : Kernel θ l D)

def add : Kernel θ l (C+D) where
  Q a p := K.Q a p + J.Q a p
  continuous a p h := (K.continuous a p h).add (J.continuous a p h)
  smooth a p h := (K.smooth a p h).add (J.smooth a p h)
  size a p ha h hx := (abs_add_le _ _).trans (add_le_add
    (K.size a p ha h hx) (J.size a p ha h hx))
  angular a p ha h hx q ho hq hv := by
    have hk := (K.smooth a p h).differentiableAt (by norm_num)
    have hj := (J.smooth a p h).differentiableAt (by norm_num)
    rw [fderiv_fun_add hk hj,_root_.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (K.angular a p ha h hx q ho hq hv)
      (J.angular a p ha h hx q ho hq hv))

def enlarge (h : C ≤ D) : Kernel θ l D where
  Q := K.Q
  continuous := K.continuous
  smooth := K.smooth
  size a p ha hs hx := (K.size a p ha hs hx).trans h
  angular a p ha hs hx q ho hq hv := (K.angular a p ha hs hx q ho hq hv).trans h

end Kernel

namespace Term

variable {θ : Voltage} {l : ℝ} (P Q T : Term θ)

def sum (a : ℝ) (p : Arg) := P.corr a p + Q.corr a p + T.corr a p

lemma sum_kernel (hl : 0 < l) : ∃ m : ℝ, 0 ≤ m ∧ ∃ K : Kernel θ l m, K.Q = P.sum Q T := by
  obtain ⟨p,hp,L,hL⟩ := P.kernel hl
  obtain ⟨q,hq,M,hM⟩ := Q.kernel hl
  obtain ⟨t,ht,N,hN⟩ := T.kernel hl
  refine ⟨p+q+t,by positivity,(L.add M).add N,?_⟩
  funext a x
  simp [Kernel.add,hL,hM,hN,sum]

end Term

variable {θ : Voltage} {τ : ℝ} (A : Current) (S : Physical)

def shifted (S : Physical) (τ : ℝ) (x : V3) := S.u x + τ

lemma shift_smooth (τ : ℝ) : ContDiff ℝ 2 (shifted S τ) := S.delay.add contDiff_const

lemma shift_pos (hτ : 0 ≤ τ) (x : V3) (hx : x ∈ S2) : 0 < shifted S τ x :=
  add_pos_of_pos_of_nonneg (S.upos x hx) hτ

def reTerm (h : τ = 0 ∨ θ.val = 1) :=
  (Term.first h S.toShape.re).sum (Term.second θ τ S.toShape.re) (A.reInsert τ θ S)

def imTerm (h : τ = 0 ∨ θ.val = 1) :=
  (Term.first h S.toShape.im).sum (Term.second θ τ S.toShape.im) (A.imInsert τ θ S)

lemma terms (h : τ = 0 ∨ θ.val = 1) {l : ℝ} (hl : 0 < l) :
    ∃ m, 0 ≤ m ∧ ∃ F G : Kernel θ l m, F.Q = reTerm A S h ∧ G.Q = imTerm A S h := by
  obtain ⟨r,hr,R,hR⟩ := (Term.first h S.toShape.re).sum_kernel
    (Term.second θ τ S.toShape.re) (A.reInsert τ θ S) hl
  obtain ⟨i,_,I,hI⟩ := (Term.first h S.toShape.im).sum_kernel
    (Term.second θ τ S.toShape.im) (A.imInsert τ θ S) hl
  exact ⟨max r i,hr.trans (le_max_left _ _),R.enlarge (le_max_left _ _),
    I.enlarge (le_max_right _ _),hR,hI⟩

end RN


end

end NullPenrose.ShearedFit
