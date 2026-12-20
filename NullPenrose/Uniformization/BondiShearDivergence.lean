module

public import NullPenrose.Uniformization.BondiRicciEstimate

/-!
# Shear divergence and the translation projection

The full divergence is expanded into the round divergence of the
metric derivative and the three types of connection error. The
translation projection of the former is an integral of the trace.
Differentiating the area condition gains one angular deviation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

variable {α : Exponent} [S : FunctionScale α]

variable {A B T : M}

/-- Twice the raised shape operator. The arguments are the metric
perturbation and the radial metric derivative. -/
def raised (T B : M) (x : Sph) (i j : Fin 3) :=
  ∑ k, inverseEntry T x k i * B (j,k) x

lemma raised_shear (A : M) (hb : Covariant B) (x : Sph) (i j : Fin 3) :
    raised (A - round) B x i j = 2 * shear A B (j,i) x := by
  have h := inverseEntry_applied A x _ (tangential hb x (basis j)) i
  simp only [mat_basis] at h
  rw [raised, h, ← mat_basis, shear_mat, Pi.smul_apply, smul_eq_mul]
  ring

lemma raised_bound (h : ‖T‖ ≤ 1/24) (B : M) (x : Sph) (i j : Fin 3) :
    |raised T B x i j| ≤ 6 * ‖B‖ := by
  refine (abs_sum3_le (c := 2 * ‖B‖) fun k => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul (inverseEntry_le h _ _ _) (entry_abs _ _ _ _) (abs_nonneg _) (by norm_num)

lemma norm_vector_bound {v : Fit.E3} {b : ℝ} (h : ∀ i, 2 * |v i| ≤ b) :
    ‖v‖ ≤ b := by
  have hb := (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (abs_nonneg _)).trans (h 0)
  refine le_of_sq_le_sq ?_ hb
  rw [EuclideanSpace.real_norm_sq_eq]
  have hs (i : Fin 3) : (v i) ^ 2 ≤ (b / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [h i]) _
  refine (Finset.sum_le_sum (fun i _ => hs i)).trans ?_
  simp
  nlinarith [sq_nonneg b]

namespace Gradient

variable (D : Gradient)

/-- Twice the covariant divergence of `S`, evaluated in the three
ambient tangent directions. -/
def twiceDiv (T B : M) (x : Sph) (j : Fin 3) :=
  ∑ i, ∑ k, (D.covD (cofactor T) x i k i * B (j,k) x +
    inverseEntry T x k i * D.covD B x i j k +
    D.christoffel T x i i k * raised T B x k j -
    D.christoffel T x k i j * raised T B x i k)

def divError (T B : M) (x : Sph) (j : Fin 3) :=
  ∑ i, ∑ k, (D.covD (cofactor T) x i k i * B (j,k) x +
    cofactor T (k,i) x * D.covD B x i j k +
    D.christoffel T x i i k * raised T B x k j -
    D.christoffel T x k i j * raised T B x i k)

lemma twiceDiv_eq (T : M) (hb : Covariant B) (x : Sph) (j : Fin 3) :
    D.twiceDiv T B x j = D.divTensor B x j + D.divError T B x j := by
  unfold twiceDiv divTensor divError
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.covD_symm hb x i i j]
  have hd : D.covD B x i j i =
      ∑ k, (if k = i then (1:ℝ) else 0) * D.covD B x i j k := by simp [ite_mul]
  rw [hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold inverseEntry
  ring

def variationPair (T B : M) (x : Sph) :=
  ‖B‖ * D.variationSize T x + ‖T‖ * D.size B x

lemma variationPair_bound (T B : M) :
    Majorant (D.variationPair T B) ((D.variationCost + D.cost) * ‖T‖ * ‖B‖) := by
  refine (((D.variation_bound T).scale (norm_nonneg B)).add
    ((D.size_bound B).scale (norm_nonneg T))).mono ?_
  exact le_of_eq (by ring)

lemma divError_bound (ht : ‖T‖ ≤ 1/24) (B : M) (x : Sph) (j : Fin 3) :
    |D.divError T B x j| ≤ 3456 * D.variationPair T B x := by
  let b := D.variationPair T B x
  have hm := (D.variation_bound T).nonneg x
  have hn := (D.size_bound B).nonneg x
  have h₁ : D.size T x * ‖B‖ ≤ b :=
    (mul_le_mul_of_nonneg_right (D.size_le_variation T x) (norm_nonneg B)).trans
      ((mul_comm _ _).trans_le (le_add_of_nonneg_right (mul_nonneg (norm_nonneg T) hn)))
  have h₂ : ‖T‖ * D.size B x ≤ b := le_add_of_nonneg_left (mul_nonneg (norm_nonneg B) hm)
  have h₃ : D.size (cofactor T) x * ‖B‖ ≤ b :=
    (mul_le_mul_of_nonneg_right (D.cofactor_size_le_variation T x) (norm_nonneg B)).trans
      ((mul_comm _ _).trans_le (le_add_of_nonneg_right (mul_nonneg (norm_nonneg T) hn)))
  have h₄ (i j k u v : Fin 3) :
      |D.christoffel T x i j k * raised T B x u v| ≤ 180 * b := by
    rw [abs_mul]
    have hl := D.christoffel_bound ht x i j k
    exact (mul_le_mul hl (raised_bound ht B x u v) (abs_nonneg _)
      ((abs_nonneg _).trans hl)).trans (by linarith only [h₁])
  refine (abs_sum3_le (c := 3 * (384 * b)) fun i => ?_).trans_eq (by unfold b; ring)
  refine abs_sum3_le fun k => ?_
  have h₅ : |D.covD (cofactor T) x i k i * B (j,k) x| ≤ 3 * b := by
    rw [abs_mul]
    have hl := D.covD_bound (cofactor T) x i k i
    exact (mul_le_mul hl (entry_abs B x j k) (abs_nonneg _)
      ((abs_nonneg _).trans hl)).trans (by linarith only [h₃])
  have h₆ : |cofactor T (k,i) x * D.covD B x i j k| ≤ 21 * b := by
    rw [abs_mul]
    exact (mul_le_mul (cofactor_entry_le _ _ _ _) (D.covD_bound _ _ _ _ _)
      (abs_nonneg _) (by positivity)).trans (by linarith only [h₂])
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₅ h₆)) (h₄ _ _ _ _ _)))
      (h₄ _ _ _ _ _))).trans_eq (by ring)

def shearCost := 9 * D.cost + 3456 * (D.variationCost + D.cost) + 18

lemma shearCost_pos : 0 < D.shearCost := by
  have h := D.cost_pos
  have k := D.variationCost_pos
  unfold shearCost
  positivity

end Gradient

variable {D : Gradient} {Y : OneForm}

/-- Realization of the divergence of the shear as an angular one-form. -/
def ShearDivergence (D : Gradient) (A B : M) (Y : OneForm) : Prop :=
  ∀ i, ∀ᵐ x ∂skyMeasure, 2 * Y x i = D.twiceDiv (A - round) B x i

namespace ShearDivergence

theorem norm (h : ShearDivergence D A B Y)
    (ha : ‖A - round‖ ≤ 1/24) (hb : Covariant B) :
    ‖Y‖ ≤ D.shearCost * ‖B‖ := by
  have hz := ((D.size_bound B).scale (by norm_num : 0 ≤ (9:ℝ))).add
    ((D.variationPair_bound (A - round) B).scale (by norm_num : 0 ≤ (3456:ℝ)))
  refine (hz.form_bound Y ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr h] with x hx
    refine norm_vector_bound fun i => ?_
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul, hx i, D.twiceDiv_eq _ hb]
    exact (abs_add_le _ _).trans
      (add_le_add (D.divTensor_bound _ _ _) (D.divError_bound ha _ _ _))
  have hn := add_pos D.variationCost_pos D.cost_pos
  have ht := mul_le_mul_of_nonneg_right (show ‖A - round‖ ≤ 1 by linarith)
    (mul_nonneg hn.le (norm_nonneg B))
  unfold Gradient.shearCost
  linarith only [ht, norm_nonneg B]

lemma coordinate (h : ShearDivergence D A B Y)
    (ha : ‖A - round‖ ≤ 1/24) (hb : Covariant B) (i : Fin 3) :
    ‖2 * P Y i - ∫ x, pt x i * Sky.tr B x ∂skyMeasure‖ ≤
      3456 * ((D.variationCost + D.cost) * ‖A - round‖ * ‖B‖) := by
  have hi : Integrable (fun x => Y x i) skyMeasure :=
    (EuclideanSpace.proj i : Fit.E3 →L[ℝ] ℝ).integrable_comp (form_integrable Y)
  let m := (D.variationPair_bound (A - round) B).scale (by norm_num : 0 ≤ (3456:ℝ))
  rw [P_coord, ← integral_const_mul, ← D.divTensor_integral hb,
    ← integral_sub (hi.const_mul _) (D.divTensor_integrable _ _)]
  refine (norm_integral_le_of_norm_le m.integrable ?_).trans m.integral_le
  filter_upwards [h i] with x hx
  rw [hx, D.twiceDiv_eq _ hb, add_sub_cancel_left]
  exact D.divError_bound ha _ _ _

theorem projected {g : ℝ → M} {t : ℝ} (h : ShearDivergence D (g t) B Y)
    (ht : ‖g t - round‖ ≤ 1/24) (hd : HasDerivAt g B t)
    (hc : ∀ᶠ r in 𝓝 t, Covariant (g r)) (hu : ∀ᶠ r in 𝓝 t, UnitArea (g r)) :
    ‖P Y‖ ≤ D.shearCost * (‖g t - round‖ * ‖B‖) := by
  have h₀ := area_deriv_norm hd hc hu
  refine norm_vector_bound fun i => ?_
  have hi : ‖∫ x, pt x i * Sky.tr B x ∂skyMeasure‖ ≤ 18 * (‖g t - round‖ * ‖B‖) := by
    refine (norm_integral_le_of_norm_le (integrable_const ‖Sky.tr B‖)
      (Eventually.of_forall fun x => ?_)).trans ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_coord_le x i)).trans
        ((Sky.tr B).norm_value x)
    rw [integral_const, probReal_univ, one_smul]
    exact h₀
  have he := (norm_le_norm_sub_add (2 * P Y i)
    (∫ x, pt x i * Sky.tr B x ∂skyMeasure)).trans
      (add_le_add (h.coordinate ht (covariant_deriv hd hc) i) hi)
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), Real.norm_eq_abs] at he
  unfold Gradient.shearCost
  linarith only [he, mul_nonneg D.cost_pos.le
    (mul_nonneg (norm_nonneg (g t - round)) (norm_nonneg B))]

end ShearDivergence

end NullPenrose.Uniformization.Bondi
