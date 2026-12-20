module

public import NullPenrose.Uniformization.BondiShear
public import NullPenrose.Uniformization.BondiOneForm

/-!
# Null-cone matter and the mixed current

We compare the true inverse metric with the round metric on
one-forms. The cone bound with the luminosity factor `r²` then yields
the mixed-current bound by integration on the sphere.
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

variable {A : M} {x : Sph} {u v : Fit.E3}

lemma inner_eq_coordinates (u v : Fit.E3) :
    inner ℝ u v = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp

lemma round_trace (x : Sph) : Sky.tr round x = 2 := by
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  have hu : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm, F.hux]
  have hv : pt x ⬝ᵥ v = 0 := by rw [dotProduct_comm, F.hvx]
  rw [tr_frame (round_covariant.normal x) F, mat_round, project_eq hu, project_eq hv, F.hu, F.hv]
  norm_num

lemma trace_sub_round (A : M) (x : Sph) : Sky.tr (A - round) x = Sky.tr A x - 2 := by
  rw [← round_trace x]
  simp only [Sky.tr, Fin.sum_univ_three, Pi.sub_apply, Scalar.sub_apply, Scalar.add_apply]
  ring

/-- Evaluation of the inverse sky metric on round-raised covectors. -/
def dualPair (A : M) (x : Sph) (u v : Fit.E3) :=
  mat (cofactor A) x (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp v

lemma metric_pair_bound (A : M) (x : Sph) (u v : Fit.E3) :
    |mat A x (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp v| ≤ 9 * ‖A‖ * ‖u‖ * ‖v‖ := by
  have hm : ‖mat A x (WithLp.ofLp u)‖ ≤ 3 * ‖A‖ * ‖u‖ :=
    ((mat A x).le_of_opNorm_le (mat_norm A x) _).trans
      (mul_le_mul_of_nonneg_left (norm_ofLp_le _) (by positivity))
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => 3 * ‖A‖ * ‖u‖ * ‖v‖) fun i _ => ?_).trans_eq ?_)
  · exact (abs_mul _ _).trans_le (mul_le_mul
      ((norm_le_pi_norm _ i).trans hm) (PiLp.norm_apply_le v i)
      (abs_nonneg _) (by positivity))
  simp
  ring

lemma dualPair_error (A : M) (hx : inner ℝ (x : Fit.E3) u = 0) (v : Fit.E3) :
    |dualPair A x u v - inner ℝ u v| ≤ 12 * ‖A - round‖ * (‖u‖ * ‖v‖) := by
  have hu : pt x ⬝ᵥ WithLp.ofLp u = 0 := (inner_eq_coordinates _ _).symm.trans hx
  have he : dualPair A x u v - inner ℝ u v =
      Sky.tr (A - round) x * inner ℝ u v -
        mat (A - round) x (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp v := by
    rw [dualPair, cofactor_mat, project_eq hu, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      inner_eq_coordinates, trace_sub_round, mat_sub, sub_apply, mat_round, project_eq hu,
      sub_dotProduct]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add ?_ (metric_pair_bound _ _ _ _)).trans
    (le_of_eq (show 3 * ‖A - round‖ * (‖u‖ * ‖v‖) + _ = _ from ?_)))
  · rw [abs_mul]
    exact mul_le_mul (((Sky.tr (A - round)).norm_value x).trans (trace_norm _))
      (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
  ring

/-- Pointwise co-metric norm squared of a tangential one-form. -/
def dualSquare (A : M) (x : Sph) (v : Fit.E3) := dualPair A x v v

lemma dualSquare_error (A : M) (hx : inner ℝ (x : Fit.E3) v = 0) :
    |dualSquare A x v - ‖v‖ ^ 2| ≤ 12 * ‖A - round‖ * ‖v‖ ^ 2 := by
  simpa only [dualSquare, real_inner_self_eq_norm_sq, sq] using dualPair_error A hx v

lemma dualSquare_comparable (h : ‖A - round‖ ≤ 1/24)
    (hx : inner ℝ (x : Fit.E3) v = 0) :
    ‖v‖ ^ 2 / 2 ≤ dualSquare A x v ∧ dualSquare A x v ≤ 2 * ‖v‖ ^ 2 := by
  have he := abs_le.mp (dualSquare_error A hx)
  have hk := mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)
  constructor <;> linarith only [he.1, he.2, hk, sq_nonneg ‖v‖]

/-- The cone inequality for a covector in the metric `q = r²h`. -/
structure MatterCone (r : ℝ) (A : M) (j : Scalar) (e : Sph → ℝ) (J : OneForm) : Prop where
  tangent : Tangent J
  outgoing : ∀ᵐ x ∂skyMeasure, 0 ≤ j x
  incoming : ∀ᵐ x ∂skyMeasure, 0 ≤ e x
  cone : ∀ᵐ x ∂skyMeasure, dualSquare A x (J x) ≤ 4 * r ^ 2 * (j x * e x)

theorem MatterCone.bound {r : ℝ} {j : Scalar} {e : Sph → ℝ} {J : OneForm}
    (h : MatterCone r A j e J) (hr : 0 ≤ r) (ha : ‖A - round‖ ≤ 1/24)
    (he : Integrable e skyMeasure) :
    ‖J‖ ≤ 3 * r * (Real.sqrt ‖j‖ * Real.sqrt (∫ x, ‖e x‖ ∂skyMeasure)) := by
  have hi : ‖J‖ ^ 2 ≤ (8 * r ^ 2 * ‖j‖) * (∫ x, ‖e x‖ ∂skyMeasure) := by
    rw [norm_sq_form, ← integral_const_mul]
    refine integral_mono_ae (form_square_integrable _) (he.norm.const_mul _) ?_
    filter_upwards [h.tangent, h.cone, h.incoming] with x hx hc hn
    have hj : j x ≤ ‖j‖ := (le_abs_self _).trans (j.norm_value x)
    have hb := (dualSquare_comparable ha hx).1.trans hc
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj hn)
      (sq_nonneg r)
    rw [Real.norm_of_nonneg hn]
    linarith only [hb, hm]
  have h₀ : 0 ≤ ∫ x, ‖e x‖ ∂skyMeasure := integral_nonneg fun _ => norm_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg j), Real.sq_sqrt h₀]
  refine hi.trans ?_
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg r) (norm_nonneg j)) h₀]

theorem square_average {w : OneForm} (h : ‖A - round‖ ≤ 1/24) (hw : Tangent w)
    {f : Sph → ℝ} (hf : Integrable f skyMeasure)
    (hs : ∀ᵐ x ∂skyMeasure, f x = dualSquare A x (w x)) :
    (∫ x, f x ∂skyMeasure) ≤ 2 * ‖w‖ ^ 2 := by
  rw [norm_sq_form, ← integral_const_mul]
  refine integral_mono_ae hf ((form_square_integrable w).const_mul _) ?_
  filter_upwards [hw, hs] with x hx h'
  exact h'.trans_le (dualSquare_comparable h hx).2

end NullPenrose.Uniformization.Bondi
