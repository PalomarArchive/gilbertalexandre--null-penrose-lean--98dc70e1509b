module

public import NullPenrose.Characteristic.SkyDesignRings

/-!
# Exact quadrature for ambient polynomials

Recover the Cartesian coordinates linearly from the two equatorial
characters. Each substitution preserves total degree, so the latitude rule
is exact on every polynomial through its stated degree.
-/

@[expose] public section

set_option autoImplicit false

namespace NullPenrose.Characteristic.SkyDesign

noncomputable section

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.SphereGreenOperator NullPenrose.Characteristic.ZonalCaps


namespace HeightRule

variable {N : ℕ} (R : HeightRule N)

/-- Intermediate monomials when converting to equatorial coordinates. -/
def mixed (i j a b c : ℕ) (v : V3) :=
  (v 0 : ℂ) ^ i * (v 1 : ℂ) ^ j * mode a b c v

lemma continuous_mixed (i j a b c : ℕ) : Continuous (mixed i j a b c) :=
  ((by fun_prop : Continuous (fun v : V3 => (v 0 : ℂ) ^ i * (v 1 : ℂ) ^ j))).mul
    (continuous_mode a b c)

lemma exact_mixed (i j a b c : ℕ) (h : i + j + a + b + c ≤ N) : R.Exact (mixed i j a b c) := by
  induction i generalizing a b with
  | zero =>
    induction j generalizing a b with
    | zero =>
      have hx : mixed 0 0 a b c = mode a b c := by ext1 v; simp [mixed]
      rw [hx]
      exact R.exact_mode a b c (by omega)
    | succ j ih =>
      refine R.combine (continuous_mixed _ _ _ _ _) (continuous_mixed _ _ _ _ _)
        (ih (a+1) b (by omega)) (ih a (b+1) (by omega))
        (-Complex.I / 2) (Complex.I / 2) fun v _ => ?_
      simp only [mixed, mode, pow_succ, pow_zero, one_mul]
      have hy : (v 1 : ℂ) = (-Complex.I / 2) * east v + (Complex.I / 2) * west v := by
        unfold east west
        linear_combination (v 1 : ℂ) * Complex.I_sq
      linear_combination
        ((v 1 : ℂ) ^ j * (east v ^ a * west v ^ b * (v 2 : ℂ) ^ c)) * hy
  | succ i ih =>
    refine R.combine (continuous_mixed _ _ _ _ _) (continuous_mixed _ _ _ _ _)
      (ih (a+1) b (by omega)) (ih a (b+1) (by omega)) (1/2) (1/2) fun v _ => ?_
    simp only [mixed, mode, pow_succ, east, west]
    ring

lemma exact_monomial {p : MvPolynomial (Fin 3) ℝ} (hp : p.totalDegree ≤ N)
    {d : Fin 3 →₀ ℕ} (hd : d ∈ p.support) :
    ∑ v ∈ R.vertices, ∏ i, v i ^ d i =
      (R.vertices.card : ℝ) * smean (fun v => ∏ i, v i ^ d i) := by
  have h := (MvPolynomial.le_totalDegree hd).trans hp
  rw [Finsupp.sum_fintype _ (fun _ e => e) (by simp), Fin.sum_univ_three] at h
  have e : mixed (d 0) (d 1) 0 0 (d 2) =
      fun v => ((∏ i, v i ^ d i : ℝ) : ℂ) := by
    ext1 v
    simp [mixed, mode, Fin.prod_univ_three]
  have he := R.exact_mixed (d 0) (d 1) 0 0 (d 2) (by omega)
  rw [Exact, e, ← Complex.ofReal_sum, cmean, integral_complex_ofReal] at he
  exact Complex.ofReal_injective (by rw [he, Complex.ofReal_mul, Complex.ofReal_natCast]; rfl)

/-- The quadrature is exact simultaneously for all real polynomials of
total degree at most `N`. -/
theorem exact_polynomial (p : MvPolynomial (Fin 3) ℝ) (hp : p.totalDegree ≤ N) :
    ∑ v ∈ R.vertices, MvPolynomial.eval v p =
      (R.vertices.card : ℝ) * smean (fun v => MvPolynomial.eval v p) := by
  simp_rw [smean, MvPolynomial.eval_eq']
  rw [Finset.sum_comm, integral_finsetSum _ (fun d _ =>
    (integrable_comp (f := fun v => ∏ i, v i ^ d i) (by fun_prop)).const_mul (p.coeff d)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.mul_sum, R.exact_monomial hp hd, integral_const_mul, smean]
  ring

theorem design (R : HeightRule N) :
    ∃ t : Finset V3, t.Nonempty ∧ (∀ c ∈ t, c ⬝ᵥ c = 1) ∧
      ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
        ∑ c ∈ t, MvPolynomial.eval c p =
          (t.card : ℝ) * ZonalCaps.smean (fun c => MvPolynomial.eval c p) :=
  ⟨R.vertices, R.nonempty_vertices, R.unit_vertices, R.exact_polynomial⟩

end HeightRule

end

end NullPenrose.Characteristic.SkyDesign
