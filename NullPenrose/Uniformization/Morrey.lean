module

public import NullPenrose.Uniformization.MorreyKernel

/-!
# Morrey's inequality in rotational coordinates

The Green representation subtracts off the average. At each point
the three rotation fields resolve the tangent projection. Hölder
pairing against the difference of two Green poles therefore bounds
the Hölder seminorm solely by the three angular derivative norms.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon

variable {F : V3 → ℝ}

/-- The rotational derivative as a continuous sky function. -/
def angular (hF : ContDiff ℝ 1 F) (i : Fin 3) : SF :=
  trace (rotD i F) (rotD_cont i hF)

lemma angular_apply (hF : ContDiff ℝ 1 F) (i : Fin 3) (x : Sph) :
    angular hF i x = rotD i F (pt x) := rfl

lemma resolution (x : Sph) {v : Fit.E3} (hv : inner ℝ v (x:Fit.E3) = 0) :
    ∑ i, inner ℝ (Om i x) v • axis i (pt x) = ofLpL v := by
  have h := congrArg ofLpL (sum_inner_Om x v)
  rw [hv, norm_sph, one_pow, one_smul, zero_smul, sub_zero, map_sum] at h
  simp only [map_smul] at h
  exact h

lemma derivative_resolved (hF : ContDiff ℝ 1 F) (x : Sph) {v : Fit.E3}
    (hv : inner ℝ v (x:Fit.E3) = 0) :
    fderiv ℝ F (pt x) (ofLpL v) = ∑ i, inner ℝ (Om i x) v * angular hF i x := by
  rw [← resolution x hv, map_sum]
  simp only [map_smul, smul_eq_mul, angular_apply, rotD]

lemma derivative_bound (hF : ContDiff ℝ 1 F) (x : Sph) {v : Fit.E3}
    (hv : inner ℝ v (x:Fit.E3) = 0) :
    ‖fderiv ℝ F (pt x) (ofLpL v)‖ ≤ ∑ i, |angular hF i x| * ‖v‖ := by
  rw [derivative_resolved hF x hv]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (om_unit_le _ x))) (abs_nonneg _)

lemma integrable_test (hF : ContDiff ℝ 1 F) (x : Sph) :
    Integrable (fun y : Sph => fderiv ℝ F (pt y) (ofLpL (gK y x))) skyMeasure := by
  obtain ⟨B, hB⟩ := exists_bound_fderiv hF
  have hm := measurable_clm_apply
    (L := fun y : Sph => fderiv ℝ F (pt y))
    (v := fun y : Sph => ofLpL (gK y x))
    ((hF.continuous_fderiv one_ne_zero).comp continuous_pt)
    (measurable_ofLp_gK_left x)
  refine (((pole_int x).norm.const_mul B)).mono' hm.aestronglyMeasurable
    (.of_forall fun y => ?_)
  exact ((fderiv ℝ F (pt y)).le_opNorm _).trans
    (mul_le_mul (hB y) (norm_ofLp_le _) (norm_nonneg _) ((norm_nonneg _).trans (hB y)))

variable (p : Index)

abbrev Derivatives := Fin 3 → Space p ℝ

def gradient (hF : ContDiff ℝ 1 F) : Derivatives p := fun i => includeC p (angular hF i)

/-- Pairing with a difference of poles. -/
lemma pole_pair (g : SF) (x z : Sph) :
    (∫ y, |g y| * ‖gK y z - gK y x‖ ∂skyMeasure) ≤
      ‖includeC p g‖ * (poleCost p ^ (1/q p) * dist x z ^ (alpha p).val) := by
  obtain ⟨hi, hb⟩ := pole_power p z x
  have hq := q_pos p
  refine (pairing p g ((pole_meas z).sub (pole_meas x)).norm.aestronglyMeasurable
    (fun _ => norm_nonneg _) hi).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hb
    (by positivity : 0 ≤ 1/q p)).trans_eq ?_
  rw [Real.mul_rpow (poleCost_pos p).le (by positivity), ← Real.rpow_mul dist_nonneg,
    alpha_eq, dist_comm]

def morreyCost : ℝ := 3 * poleCost p ^ (1/q p)

lemma morreyCost_pos : 0 < morreyCost p := by
  have := poleCost_pos p
  unfold morreyCost
  positivity

/-- Morrey estimate without any assumed Sobolev embedding. -/
theorem morrey (hF : ContDiff ℝ 1 F) :
    HolderPower (alpha p) (trace F hF.continuous) (morreyCost p * ‖gradient p hF‖) := by
  intro x z
  let P (w y : Sph) := fderiv ℝ F (pt y) (ofLpL (gK y w))
  let L (i : Fin 3) (y : Sph) := |angular hF i y| * ‖gK y z - gK y x‖
  have hi (i) : Integrable (L i) skyMeasure := by
    have h₁ : Integrable (fun y : Sph => gK y z - gK y x) skyMeasure :=
      (pole_int z).sub (pole_int x)
    refine h₁.norm.bdd_mul (c := ‖angular hF i‖) (angular hF i).continuous.abs.aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (angular hF i).norm_coe_le_norm y
  have him (y : Sph) : ‖P z y - P x y‖ ≤ ∑ i, L i y := by
    unfold P
    rw [← map_sub, ← map_sub]
    apply derivative_bound hF
    rw [inner_sub_left, ← dotE_eq_inner, ← dotE_eq_inner,
      gK_tangent _ _ (dotE_sph _), gK_tangent _ _ (dotE_sph _), sub_zero]
  have he : trace F hF.continuous x - trace F hF.continuous z =
      ∫ y, P z y - P x y ∂skyMeasure := by
    rw [integral_sub (integrable_test hF z) (integrable_test hF x)]
    change F (pt x) - F (pt z) =
      (∫ y : Sph, fderiv ℝ F (pt y) (WithLp.ofLp (gK y z)) ∂skyMeasure) -
      ∫ y : Sph, fderiv ℝ F (pt y) (WithLp.ofLp (gK y x)) ∂skyMeasure
    rw [greenRep hF, greenRep hF]
    ring
  rw [he]
  refine (norm_integral_le_of_norm_le (integrable_finsetSum _ fun i _ => hi i)
    (.of_forall him)).trans ?_
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hm (i : Fin 3) : (∫ y, L i y ∂skyMeasure) ≤
      ‖gradient p hF‖ * (poleCost p ^ (1/q p) * dist x z ^ (alpha p).val) :=
    (pole_pair p (angular hF i) x z).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm (gradient p hF) i)
        (mul_nonneg (Real.rpow_nonneg (poleCost_pos p).le _) (by positivity)))
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hm i).trans_eq ?_
  rw [Fin.sum_univ_three, chord, morreyCost]
  ring

end

end NullPenrose.Uniformization.Sobolev
