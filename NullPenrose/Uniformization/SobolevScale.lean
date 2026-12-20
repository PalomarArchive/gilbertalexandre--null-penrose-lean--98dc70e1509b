module

public import NullPenrose.Uniformization.SobolevGreen

/-!
# The Sobolev scale on the sky

Rotating a smooth approximation before applying the Green operator
gives a Cauchy sequence in the first-order graph. Morrey control
identifies the limit with the classical derivative of the potential.
This closes the Green estimates in the concrete graph norm for every
finite real exponent greater than two.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon

local notation "Lin" => Fit.E3 →L[ℝ] ℝ

variable {p : Index} {F : ℕ → Smooth} {f : W1 p}

theorem centered_limit
    (hF : Tendsto (fun n => jet p (F n)) atTop (𝓝 (f.sf, f.D))) (x : Sph) :
    Tendsto (fun n => Lg (F n).sf x) atTop (𝓝 (Lg f.sf x)) := by
  obtain ⟨B, hB⟩ := (hF.snd_nhds.norm.const_mul (morreyCost p)).bddAbove_range
  obtain ⟨hi, _⟩ := Power.cap (alpha p) x (R := 2) (by norm_num)
  have hc (n : ℕ) : 0 ≤ morreyCost p * ‖gradient p (F n).c1‖ :=
    mul_nonneg (morreyCost_pos p).le (norm_nonneg _)
  have he (y : Sph) : Tendsto (fun n => (F n).sf y) atTop (𝓝 (f y)) :=
    ((ContinuousMap.evalCLM ℝ y).continuous.tendsto _).comp hF.fst_nhds
  refine tendsto_integral_of_dominated_convergence _ ?_ (hi.const_mul (Power.size * B)) ?_ ?_
  · exact fun n => (Power.int_center (morrey p (F n).c1) (hc n) x).aestronglyMeasurable
  · intro n
    refine .of_forall fun y => ?_
    rw [indicator_of_mem (show ‖(y:Fit.E3) - x‖ ∈ Iic 2 from norm_sub_le_two y x)]
    refine (Power.center_estimate (morrey p (F n).c1) (hc n) Power.dk_bound).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB (mem_range_self n)) Power.size_pos.le) (by positivity)
  · exact .of_forall fun y => ((he y).sub (he x)).smul tendsto_const_nhds

theorem derivative_limit
    (hF : Tendsto (fun n => jet p (F n)) atTop (𝓝 (f.sf, f.D))) (x : Sph) :
    Tendsto (fun n => fderiv ℝ (greenE (F n).sf) (x:Fit.E3)) atTop
      (𝓝 (fderiv ℝ (greenE f.sf) (x:Fit.E3))) := by
  have he (g : SF) {C : ℝ} (hg : HolderPower (alpha p) g C) (hC : 0 ≤ C) :
      fderiv ℝ (greenE g) (x:Fit.E3) = (Lg g x).comp (fderiv ℝ nrmE x) := by
    rw [((Power.derivative (f := g) hg hC).1 _ (sph_ne_zero x)).fderiv, greenE', radE_sph]
  obtain ⟨H, hH, hp⟩ := f.holder
  rw [he _ hp hH]
  have ht (n : ℕ) := he (F n).sf (morrey p (F n).c1)
    (mul_nonneg (morreyCost_pos p).le (norm_nonneg _))
  simp_rw [ht]
  have h : Continuous (fun L : Fit.E3 →L[ℝ] Fit.E3 => L.comp (fderiv ℝ nrmE x)) :=
    continuous_id.clm_comp continuous_const
  exact (h.tendsto _).comp (centered_limit hF x)

lemma rise_realized (f : W1 p) (i : Fin 3) (L : Lin) :
    Realized p (fun x => L (fderiv ℝ (greenE f.sf) x (Om i x) - Om i (greenOp f.sf x))) := by
  obtain ⟨F, hF⟩ := f.graph.approximate
  have hc : CauchySeq fun n => includeC p ((F n).rotate i).sf :=
    (tendsto_pi_nhds.mp hF.snd_nhds i).cauchySeq
  refine realized_limits p (F := fun n => (F n).rotate i) hc
    (u := fun x => fderiv ℝ (greenE f.sf) x (Om i x) - Om i (greenOp f.sf x)) (fun x => ?_) L
  have hd := ((ContinuousLinearMap.apply ℝ Fit.E3 (Om i x)).continuous.tendsto _).comp
    (derivative_limit hF x)
  have hg : Tendsto (fun n => Om i (greenOp (F n).sf x)) atTop (𝓝 (Om i (greenOp f.sf x))) :=
    (((Om i).continuous.comp ((ContinuousMap.evalCLM ℝ x).continuous.comp
      greenOp.continuous)).tendsto _).comp hF.fst_nhds
  refine (hd.sub hg).congr' (.of_forall fun n => ?_)
  change fderiv ℝ (greenE (trace (F n).val (F n).c1.continuous)) x (Om i x) -
    Om i (greenOp (F n).sf x) = rise i (F n).c1 x
  rw [rise_eq i (F n).c1]
  exact add_sub_cancel_left _ _

lemma rotated_realized (f : W1 p) (i : Fin 3) (L : Lin) :
    Realized p (fun x => L (fderiv ℝ (greenE f.sf) x (Om i x))) := by
  have hr := (green_realized p f (L.comp (Om i))).add (rise_realized f i L)
  simp only [ContinuousLinearMap.comp_apply, map_sub, add_sub_cancel] at hr
  exact hr

theorem derivative_realized (f : W1 p) (L : Lin) (v : Fit.E3) :
    Realized p (fun x => L (fderiv ℝ (greenE f.sf) x v)) := by
  obtain ⟨H, hH, hp⟩ := f.holder
  have hdif (x : Sph) : DifferentiableAt ℝ (greenE f.sf) x :=
    ((Power.derivative (f := f.sf) hp hH).1 _ (sph_ne_zero x)).differentiableAt
  have he (x : Sph) : L (fderiv ℝ (greenE f.sf) x v) =
      ∑ i, inner ℝ v (Om i x) * L (fderiv ℝ (greenE f.sf) x (Om i x)) := by
    conv_lhs => rw [fderiv_greenE_eq (sph_ne_zero x) (by rw [radE_sph]; exact hdif x)]
    simp only [radE_sph, norm_sph, one_pow, inv_one, one_smul, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_sum,
      map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [funext he]
  exact Realized.sum _ fun i =>
    (Realized.coord p ((innerSL ℝ v).comp (Om i))).mul (rotated_realized f i L)

/-- The concrete first-order Sobolev Banach algebra on the sphere. -/
@[instance_reducible] def scale (p : Index) : FunctionScale (alpha p) where
  Base := W1 p
  embed := W1.embed
  inj := fun _ _ h => W1.ext fun x => DFunLike.congr_fun h x
  bounded := W1.sf_le
  power := W1.holder
  coord := Realized.coord p
  value := green_realized p
  derivative := derivative_realized

end

end NullPenrose.Uniformization.Sobolev