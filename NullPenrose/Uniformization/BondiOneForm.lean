module

public import NullPenrose.Uniformization.BondiDual

/-!
# One-form radiation on the limiting sky

We use the actual Hilbert space of square-integrable ambient vectors
for the connection and current, with the round metric identifying
covectors and vectors. On tangential fields the vector average is the
triple of round-gradient translation tests.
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



/-- The fixed angular Hilbert space for the radial connection equation. -/
abbrev OneForm := Lp Fit.E3 2 skyMeasure

lemma form_integrable (w : OneForm) : Integrable (fun x => w x) skyMeasure :=
  (Lp.memLp w).integrable (by norm_num)

lemma form_square_integrable (w : OneForm) :
    Integrable (fun x => ‖w x‖ ^ 2) skyMeasure := by
  have h : MemLp (fun x => w x) (↑(2:ℕ)) skyMeasure := by simpa using Lp.memLp w
  exact h.integrable_norm_pow (by norm_num)

lemma norm_sq_form (w : OneForm) : ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂skyMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma form_l1_le (w : OneForm) : (∫ x, ‖w x‖ ∂skyMeasure) ≤ ‖w‖ := by
  let m := ∫ x, ‖w x‖ ∂skyMeasure
  have h := form_square_integrable w
  have hi := (form_integrable w).norm.const_mul (2*m)
  have h₀ : 0 ≤ ∫ x, (‖w x‖ ^ 2 - 2*m*‖w x‖) + m^2 ∂skyMeasure :=
    integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (‖w x‖ - m)]
  have hj : Integrable (fun x => ‖w x‖ ^ 2 - 2*m*‖w x‖) skyMeasure := h.sub hi
  rw [integral_add hj (integrable_const (m^2)), integral_sub h hi,
    integral_const_mul, ← norm_sq_form, integral_const] at h₀
  simp only [probReal_univ, one_smul] at h₀
  change m ≤ ‖w‖
  change 0 ≤ ‖w‖ ^ 2 - 2 * m * m + m ^ 2 at h₀
  nlinarith [norm_nonneg w]

/-- The three translation modes in generator labels. -/
def P : OneForm →L[ℝ] Fit.E3 :=
  LinearMap.mkContinuous
    ({ toFun w := ∫ x, w x ∂skyMeasure
       map_add' u v := by
         rw [integral_congr_ae (Lp.coeFn_add u v)]
         exact integral_add (form_integrable u) (form_integrable v)
       map_smul' c u := by
         rw [integral_congr_ae (Lp.coeFn_smul c u)]
         exact integral_smul c (fun x => u x)
    } : OneForm →ₗ[ℝ] Fit.E3)
    1 (fun w => (norm_integral_le_integral_norm _).trans ((form_l1_le w).trans_eq
      (one_mul _).symm))

lemma P_apply (w : OneForm) : P w = ∫ x, w x ∂skyMeasure := rfl

lemma P_norm (w : OneForm) : ‖P w‖ ≤ ‖w‖ :=
  (norm_integral_le_integral_norm _).trans (form_l1_le w)

/-- Tangency against the limiting unit normal. -/
def Tangent (w : OneForm) : Prop :=
  ∀ᵐ (x : Sph) ∂skyMeasure, inner ℝ (x : Fit.E3) (w x) = 0

def coordGradient (x : Sph) (i : Fin 3) : Fit.E3 :=
  EuclideanSpace.single i (1 : ℝ) - ((x:Fit.E3) i) • (x:Fit.E3)

lemma P_coord (w : OneForm) (i : Fin 3) :
    P w i = ∫ x, w x i ∂skyMeasure :=
  ((EuclideanSpace.proj i).integral_comp_comm (form_integrable w)).symm

theorem P_gradient {w : OneForm} (h : Tangent w) (i : Fin 3) :
    Integrable (fun x => inner ℝ (coordGradient x i) (w x)) skyMeasure ∧
    P w i = ∫ x, inner ℝ (coordGradient x i) (w x) ∂skyMeasure := by
  have he : (fun x => w x i) =ᵐ[skyMeasure]
      (fun x => inner ℝ (coordGradient x i) (w x)) := by
    filter_upwards [h] with x hx
    simp [coordGradient, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left, hx]
  have hi : Integrable (fun x => w x i) skyMeasure :=
    (EuclideanSpace.proj i : Fit.E3 →L[ℝ] ℝ).integrable_comp (form_integrable w)
  exact ⟨hi.congr he,
    (P_coord w i).trans (integral_congr_ae he)⟩

end NullPenrose.Uniformization.Bondi
