module

public import NullPenrose.Characteristic.SkyDesignRotation

/-!
# Coordinate filtration of ambient polynomials

A degree bound on a polynomial function is equivalent to a construction
using constants, linear combinations and coordinate multiplication. The
infinitesimal rotations preserve the same degree bound. This formulation
keeps all estimates on degree independent of any choice of representatives
modulo the sphere equation.
-/

@[expose] public section

set_option autoImplicit false

namespace NullPenrose.Characteristic.SkyDesign

noncomputable section

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.SphereGreenOperator NullPenrose.Characteristic.ZonalCaps


/-- The coordinate filtration, with a bound on the total degree. -/
inductive Degree : ℕ → (V3 → ℝ) → Prop where
  | const (n : ℕ) (a : ℝ) : Degree n (fun _ => a)
  | add {n : ℕ} {f g : V3 → ℝ} : Degree n f → Degree n g → Degree n (fun x => f x + g x)
  | coord {n : ℕ} {f : V3 → ℝ} (i : Fin 3) : Degree n f → Degree (n + 1) (fun x => x i * f x)

namespace Degree

variable {n : ℕ} {f g : V3 → ℝ}

lemma smooth (hf : Degree n f) : ContDiff ℝ 1 f := by
  induction hf with
  | const => exact contDiff_const
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | coord i _ ih => exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).mul ih

lemma scale (hf : Degree n f) (c : ℝ) : Degree n (fun x => c * f x) := by
  induction hf with
  | const => exact const _ _
  | add _ _ ih₁ ih₂ =>
    simp only [mul_add]
    exact ih₁.add ih₂
  | coord i _ ih =>
    simp_rw [mul_left_comm c]
    exact ih.coord i

lemma sub (hf : Degree n f) (hg : Degree n g) : Degree n (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma sum {ι : Type*} (s : Finset ι) (F : ι → V3 → ℝ) (hF : ∀ i ∈ s, Degree n (F i)) :
    Degree n (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const n 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

lemma pow_coord (hf : Degree n f) (i : Fin 3) (d : ℕ) :
    Degree (n+d) (fun x => x i ^ d * f x) := by
  induction d with
  | zero => simpa using hf
  | succ d ih =>
    simp only [pow_succ', mul_assoc]
    exact ih.coord i

lemma of_polynomial (p : MvPolynomial (Fin 3) ℝ) (hp : p.totalDegree ≤ n) :
    Degree n (fun x => MvPolynomial.eval x p) := by
  simp_rw [MvPolynomial.eval_eq']
  refine sum p.support (fun d x => p.coeff d * ∏ i, x i ^ d i) fun d hd => ?_
  have h := (MvPolynomial.le_totalDegree hd).trans hp
  rw [Finsupp.sum_fintype _ (fun _ e => e) (by simp), Fin.sum_univ_three] at h
  let k := n - (d 0 + d 1 + d 2)
  have hb := (((const k (p.coeff d)).pow_coord 2 (d 2)).pow_coord 1 (d 1)).pow_coord 0 (d 0)
  have he : k + d 2 + d 1 + d 0 = n := by unfold k; omega
  rw [he] at hb
  convert hb using 1
  ext1 x
  rw [Fin.prod_univ_three]
  ring

lemma polynomial (hf : Degree n f) :
    ∃ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ n ∧ ∀ x, MvPolynomial.eval x p = f x := by
  induction hf with
  | const n a =>
    exact ⟨MvPolynomial.C a, by simp, fun x => MvPolynomial.eval_C _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, ep⟩ := ih₁
    obtain ⟨q, hq, eq⟩ := ih₂
    exact ⟨p + q, (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq),
      fun x => by rw [map_add, ep, eq]⟩
  | coord i _ ih =>
    obtain ⟨p, hp, ep⟩ := ih
    refine ⟨p * MvPolynomial.X i, (MvPolynomial.totalDegree_mul _ _).trans ?_, fun x => ?_⟩
    · rw [MvPolynomial.totalDegree_X]
      omega
    rw [map_mul, ep, MvPolynomial.eval_X, mul_comm]

lemma angular_coord {h : V3 → ℝ} (hh : ContDiff ℝ 1 h) (i j k : Fin 3) :
    angular i j (fun x => x k * h x) =
      fun x => x k * angular i j h x +
        ((Pi.single j 1 : V3) k * (x i * h x) - (Pi.single i 1 : V3) k * (x j * h x)) := by
  let L : V3 →L[ℝ] ℝ := ContinuousLinearMap.proj k
  ext1 x
  have e : fderiv ℝ (fun y => y k * h y) x = x k • fderiv ℝ h x + h x • L :=
    (L.hasFDerivAt.mul (((hh.differentiable one_ne_zero) x).hasFDerivAt)).fderiv
  rw [angular, e, add_apply, smul_apply, smul_apply, angular]
  simp only [smul_eq_mul, L, ContinuousLinearMap.proj_apply, spin_apply,
    Pi.sub_apply, Pi.smul_apply, dotProduct_single, mul_one]
  ring

/-- Rotation differentiations preserve the coordinate filtration. -/
theorem rotate (hf : Degree n f) (i j : Fin 3) : Degree n (angular i j f) := by
  induction hf with
  | const n a =>
    have he : angular i j (fun _ => a) = fun _ => 0 := by ext1 x; simp [angular]
    rw [he]
    exact const n 0
  | @add n f g hf hg ih₁ ih₂ =>
    have he : angular i j (fun x => f x + g x) = fun x => angular i j f x + angular i j g x := by
      ext1 x
      rw [angular, fderiv_fun_add (hf.smooth.differentiable one_ne_zero x)
        (hg.smooth.differentiable one_ne_zero x), add_apply]
      rfl
    rw [he]
    exact ih₁.add ih₂
  | coord k hf ih =>
    rw [angular_coord hf.smooth]
    exact (ih.coord k).add (((hf.coord i).scale _).sub ((hf.coord j).scale _))

end Degree

end

end NullPenrose.Characteristic.SkyDesign
