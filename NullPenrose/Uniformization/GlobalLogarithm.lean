module

public import NullPenrose.Uniformization.GlobalLaplacian

/-!
# Evaluation on a smooth L² rotation orbit

The polynomial primitives sum in L², uniformly in the pole.
Thus two rotation derivatives suffice to evaluate a function
in the Hilbert norm.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Sobolev.Mollifier

/-- The map from continuous functions into the Hilbert space. -/
def incl : SF →L[ℝ] Hilbert := ContinuousMap.toLp 2 skyMeasure ℝ

lemma incl_ae (f : SF) : (incl f : Sph → ℝ) =ᵐ[skyMeasure] f :=
  ContinuousMap.coeFn_toLp skyMeasure f

lemma inner_incl (f g : SF) : ⟪incl f, incl g⟫ = ∫ y, f y * g y ∂skyMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [incl_ae f, incl_ae g] with y hy hz
  rw [hy,hz,Real.inner_apply,mul_comm]

def summand (k : ℕ) (x : Sph) : SF :=
  ⟨_, (term_smooth k (pt x)).continuous.comp continuous_pt⟩

lemma summand_apply (k : ℕ) (x y : Sph) : summand k x y = term k (pt x) (pt y) := rfl

lemma summand_cont (k : ℕ) : Continuous (summand k) := by
  have h : Continuous (fun p : Sph × Sph => term k (pt p.1) (pt p.2)) := by
    have hl := continuous_pt.comp (continuous_fst (Y := Sph))
    have hr := continuous_pt.comp (continuous_snd (X := Sph))
    simp only [term, base, dotProduct]
    fun_prop
  exact (ContinuousMap.curry (⟨_,h⟩ : C(Sph × Sph,ℝ))).continuous


lemma summand_norm_sq (k : ℕ) (x : Sph) :
    ‖incl (summand k x)‖ ^ 2 = 1 / ((k+1 : ℝ)^2 * (2*(k+1)+1)) := by
  have h (y : Sph) : summand k x y * summand k x y =
      Mollifier.kernel (2*(k+1)) (pt x) (pt y) /
        ((k+1 : ℝ)^2 * (2*(k+1)+1)) := by
    simp only [summand_apply, term, Mollifier.kernel, Nat.cast_add,
      Nat.cast_one, two_mul (k+1), pow_add]
    field_simp
    ring
  rw [← real_inner_self_eq_norm_sq, inner_incl]
  simp_rw [h]
  rw [integral_div,mass]

lemma summand_norm (k : ℕ) (x : Sph) :
    ‖incl (summand k x)‖ ≤ 1 / (k+1 : ℝ) ^ (3/2 : ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [summand_norm_sq, div_pow, one_pow, ← Real.rpow_mul_natCast (by positivity),
    show (3/2:ℝ) * ((2:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hn : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg (sq_nonneg ((k:ℝ)+1)) (by linarith : 0 ≤ (k:ℝ)+2)]

def increment (k : ℕ) : C(Sph, Hilbert) :=
  ⟨fun x => incl (summand k x), incl.continuous.comp (summand_cont k)⟩

theorem summable_increment : Summable increment := by
  have hs := Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3/2 : ℝ))
  refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hs) (fun k => ?_)
  rw [Nat.cast_add, Nat.cast_one]
  exact (ContinuousMap.norm_le _ (by positivity)).mpr (summand_norm k)

def logarithm : C(Sph, Hilbert) := ∑' k, increment k

theorem increments :
    Tendsto (fun n => ∑ k ∈ Finset.range n, increment k) atTop (𝓝 logarithm) :=
  summable_increment.hasSum.tendsto_sum_nat

lemma increments_at (x : Sph) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, incl (summand k x)) atTop (𝓝 (logarithm x)) :=
  (ContinuousMap.hasSum_apply summable_increment.hasSum x).tendsto_sum_nat

end

end NullPenrose.Uniformization.Global
