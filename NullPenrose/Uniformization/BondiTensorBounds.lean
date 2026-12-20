module

public import NullPenrose.Uniformization.BondiDivergence

/-!
# Square-integrable bounds for angular derivatives

The controlling scalar includes the nine weak gradients and the
supremum of the tensor entries. Products of any two such bounds are
integrable and obey the corresponding multiplicative estimate.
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



/-- A nonnegative scalar majorant and its rigorous Hilbert bound. -/
structure Majorant (f : Sph → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  mem : MemLp f 2 skyMeasure
  bound : ‖mem.toLp f‖ ≤ b

namespace Majorant

variable {f g : Sph → ℝ} {b c : ℝ}

lemma pos (hf : Majorant f b) : 0 ≤ b := (norm_nonneg _).trans hf.bound

lemma mono (hf : Majorant f b) (h : b ≤ c) : Majorant f c :=
  ⟨hf.nonneg, hf.mem, hf.bound.trans h⟩

lemma constant (hb : 0 ≤ b) : Majorant (fun _ => b) b := by
  refine ⟨fun _ => hb, memLp_const _, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_const _ (by norm_num) (NeZero.ne skyMeasure)]
  simp [Real.norm_of_nonneg hb]

lemma add (hf : Majorant f b) (hg : Majorant g c) :
    Majorant (fun x => f x + g x) (b + c) := by
  refine ⟨fun x => add_nonneg (hf.nonneg x) (hg.nonneg x), hf.mem.add hg.mem, ?_⟩
  exact (congrArg norm (hf.mem.toLp_add hg.mem)).trans_le
    ((norm_add_le _ _).trans (add_le_add hf.bound hg.bound))

lemma scale (hf : Majorant f b) (hc : 0 ≤ c) :
    Majorant (fun x => c * f x) (c * b) := by
  refine ⟨fun x => mul_nonneg hc (hf.nonneg x), hf.mem.const_mul c, ?_⟩
  refine (congrArg norm (hf.mem.toLp_const_smul c)).trans_le ?_
  rw [norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hf.bound hc

lemma form (w : OneForm) : Majorant (fun x => ‖w x‖) ‖w‖ := by
  refine ⟨fun _ => norm_nonneg _, (Lp.memLp _).norm, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_norm _ (form_integrable w).aestronglyMeasurable, Lp.norm_def]

lemma sum {ι : Type*} (s : Finset ι) {F : ι → Sph → ℝ}
    (h : ∀ i, Majorant (F i) b) :
    Majorant (fun x => ∑ i ∈ s, F i x) (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (le_refl (0:ℝ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    exact ((h i).add ih).mono (le_of_eq (add_comm _ _))

lemma integrable (hf : Majorant f b) : Integrable f skyMeasure :=
  hf.mem.integrable (by norm_num)

lemma product (hf : Majorant f b) (hg : Majorant g c) :
    Integrable (fun x => f x * g x) skyMeasure := hf.mem.integrable_mul hg.mem

lemma product_le (hf : Majorant f b) (hg : Majorant g c) :
    (∫ x, f x * g x ∂skyMeasure) ≤ b * c := by
  have he : (∫ x, f x * g x ∂skyMeasure) = inner ℝ (hf.mem.toLp f) (hg.mem.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.mem.coeFn_toLp, hg.mem.coeFn_toLp] with x hx hy
    simp only [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [he]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hf.bound hg.bound (norm_nonneg _) hf.pos))

lemma integral_le (hf : Majorant f b) : (∫ x, f x ∂skyMeasure) ≤ b := by
  simpa using hf.product_le (constant zero_le_one)

lemma form_bound (hf : Majorant f b) (w : OneForm)
    (h : ∀ᵐ x ∂skyMeasure, ‖w x‖ ≤ f x) : ‖w‖ ≤ b := by
  refine Lp.norm_le_norm_of_ae_le ?_ |>.trans hf.bound
  filter_upwards [h, hf.mem.coeFn_toLp] with x hx hy
  rw [hy, Real.norm_of_nonneg (hf.nonneg x)]
  exact hx

end Majorant

variable {α : Exponent} [S : FunctionScale α]

namespace Gradient

variable (D : Gradient)

/-- Pointwise size of one tensor and all its first weak derivatives. -/
def size (A : M) (x : Sph) : ℝ := ‖A‖ + ∑ p, ‖D.op (A p) x‖

def cost : ℝ := 1 + 9 * ‖D.op‖

lemma cost_pos : 0 < D.cost := by unfold cost; positivity

lemma size_bound (A : M) : Majorant (D.size A) (D.cost * ‖A‖) := by
  have h (p : Index) : Majorant (fun x => ‖D.op (A p) x‖) (‖D.op‖ * ‖A‖) :=
    (Majorant.form _).mono ((D.op.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm A p) (norm_nonneg _)))
  refine ((Majorant.constant (norm_nonneg A)).add (Majorant.sum Finset.univ h)).mono ?_
  norm_num [cost, Index]
  exact le_of_eq (by ring)

lemma norm_le_size (A : M) (x : Sph) : ‖A‖ ≤ D.size A x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

lemma size_grad (A : M) (x : Sph) (p : Index) : ‖D.op (A p) x‖ ≤ D.size A x := by
  exact (Finset.single_le_sum (f := fun q => ‖D.op (A q) x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ p)).trans
      (le_add_of_nonneg_left (norm_nonneg A))

end Gradient

lemma entry_abs (A : M) (x : Sph) (i j : Fin 3) :
    |A (i,j) x| ≤ ‖A‖ := ((A (i,j)).norm_value x).trans (norm_le_pi_norm A _)

lemma cofactor_norm (A : M) : ‖cofactor A‖ ≤ (3 * ‖round‖ + 1) * ‖A‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (trace_norm A) (norm_le_pi_norm round p)
      (norm_nonneg _) (by positivity))) (norm_le_pi_norm A p)).trans_eq (by ring))

lemma cofactor_sub_round (A : M) : cofactor (A - round) = cofactor A - round := by
  ext p x
  simp only [cofactor, Pi.sub_apply, Scalar.sub_apply, Scalar.mul_apply, trace_sub_round]
  ring

namespace Gradient

variable (D : Gradient)

def variationSize (A : M) (x : Sph) := D.size A x + D.size (cofactor A) x

def variationCost : ℝ := D.cost * (3 * ‖round‖ + 2)

lemma variationCost_pos : 0 < D.variationCost :=
  mul_pos D.cost_pos (by positivity)

lemma variation_bound (A : M) : Majorant (D.variationSize A) (D.variationCost * ‖A‖) := by
  refine ((D.size_bound A).add (D.size_bound (cofactor A))).mono ?_
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (cofactor_norm A)
    D.cost_pos.le) _).trans_eq (by unfold variationCost; ring)

end Gradient

end NullPenrose.Uniformization.Bondi
