module

public import NullPenrose.Uniformization.CZRotation

/-!
# A quadratic energy estimate for the rotation commutator

For `B = G f`, the tangential gradient of `B · Ωᵢ x` is `G(Rᵢ f)`.
The curl-free identity interchanges the two derivative arguments.
Testing the weak divergence equation with this scalar and integrating
the rotation by parts gives an `L²` estimate with constant one.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Calderon

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder

lemma curl_symmetric {B : V3 → V3} (hc : ∀ θ φ, curlS B θ φ = 0) (x : Sph)
    {u v : V3} (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0) :
    fderiv ℝ B (pt x) u ⬝ᵥ v = fderiv ℝ B (pt x) v ⬝ᵥ u := by
  obtain ⟨⟨θ, φ⟩, _, rfl⟩ := exists_skyDomain_eq x
  simp only [pt_skyPt] at hu hv ⊢
  have h := sub_eq_zero.mp (hc θ φ)
  have h₁ := (frameS θ φ).decomp u
  have h₂ := (frameS θ φ).decomp v
  rw [hu, zero_smul, add_zero] at h₁
  rw [hv, zero_smul, add_zero] at h₂
  rw [h₁, h₂]
  simp only [map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h]
  ring

def dotBL : V3 →L[ℝ] V3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := dotLV
    map_add' u v := by
      apply ContinuousLinearMap.ext
      intro w
      exact add_dotProduct u v w
    map_smul' c u := by
      apply ContinuousLinearMap.ext
      intro w
      exact smul_dotProduct c u w }

/-- Scalar whose tangential gradient is the commutator. -/
def test (i : Fin 3) (f : SF) (v : V3) := axis i v ⬝ᵥ greenExt f v

variable {F : V3 → ℝ}

lemma test_C1 (i : Fin 3) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (test i (trace F hF.continuous)) :=
  (dotBL.comp (axis i)).contDiff.clm_apply (contDiff_greenExt F (k := 1) hF)

theorem test_grad (i : Fin 3) (hF : ContDiff ℝ 1 F) (x : Sph)
    {u : V3} (hu : u ⬝ᵥ pt x = 0) :
    fderiv ℝ (test i (trace F hF.continuous)) (pt x) u = ofLpL (rise i hF x) ⬝ᵥ u := by
  let B := greenExt (trace F hF.continuous)
  have hB : ContDiff ℝ 1 B := contDiff_greenExt F (k := 1) hF
  have hcurl : ∀ θ φ, curlS B θ φ = 0 :=
    (greenOp_inverts F (k := 1) hF le_rfl).2.2.2.2
  have hd := ((dotBL.comp (axis i)).hasFDerivAt (x := pt x)).clm_apply
    (hB.differentiable one_ne_zero (pt x)).hasFDerivAt
  change fderiv ℝ (fun v => (dotBL.comp (axis i) v) (B v)) (pt x) u = _
  rw [hd.fderiv]
  change axis i (pt x) ⬝ᵥ fderiv ℝ B (pt x) u + axis i u ⬝ᵥ B (pt x) = _
  rw [dotProduct_comm, curl_symmetric hcurl x hu (axis_perp i _)]
  change fderiv ℝ (greenExt (trace F hF.continuous)) (pt x) (axis i (pt x)) ⬝ᵥ u + _ = _
  rw [rise_ext i hF, add_dotProduct]
  have he : axis i (B (pt x)) ⬝ᵥ u = -(axis i u ⬝ᵥ B (pt x)) := by
    rw [(rotFam i).hskew, dotProduct_comm]
  unfold B at *
  rw [he]
  ring

lemma test_d_bound (i : Fin 3) (hF : ContDiff ℝ 1 F) (x : Sph) :
    |rotD i (test i (trace F hF.continuous)) (pt x)| ≤ ‖rise i hF x‖ := by
  rw [rotD, test_grad i hF x (axis_perp i _)]
  change |dotE (rise i hF x) (Om i x)| ≤ _
  rw [dotE_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (om_unit_le i x))

theorem energy_identity (i : Fin 3) (hF : ContDiff ℝ 1 F) :
    (∫ x, ‖rise i hF x‖ ^ 2 ∂skyMeasure) =
      ∫ x, F (pt x) * rotD i (test i (trace F hF.continuous)) (pt x) ∂skyMeasure := by
  have h := weak_div_greenOp (test_C1 i hF) (trace (rotD i F) (rotD_cont i hF))
  simp only [trace_apply, rotD_mean i hF, zero_mul, zero_sub] at h
  rw [rotD_skew i hF (test_C1 i hF), neg_neg] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change ‖rise i hF x‖ ^ 2 =
    fderiv ℝ (test i (trace F hF.continuous)) (pt x) (ofLpL (rise i hF x))
  rw [test_grad i hF x (rise_tan i hF x)]
  change ‖rise i hF x‖ ^ 2 = dotE (rise i hF x) (rise i hF x)
  rw [dotE_eq_inner, real_inner_self_eq_norm_sq]

theorem rise_energy (i : Fin 3) (hF : ContDiff ℝ 1 F) :
    (∫ x, ‖rise i hF x‖ ^ 2 ∂skyMeasure) ≤ ∫ x, |F (pt x)| ^ 2 ∂skyMeasure := by
  let f (x : Sph) := F (pt x)
  let g (x : Sph) := ‖rise i hF x‖
  let h (x : Sph) := rotD i (test i (trace F hF.continuous)) (pt x)
  have hf : Continuous f := hF.continuous.comp continuous_pt
  have hg : Continuous g := (rise i hF).continuous.norm
  have hh : Continuous h := (rotD_cont i (test_C1 i hF)).comp continuous_pt
  have hy (x : Sph) : 2 * (f x * h x) ≤ |f x| ^ 2 + g x ^ 2 := by
    have hb : |h x| ≤ g x := test_d_bound i hF x
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hsq ⊢
    nlinarith [sq_nonneg (f x - h x)]
  have h₁ : Integrable (fun x => 2 * (f x * h x)) skyMeasure :=
    int_cont (continuous_const.mul (hf.mul hh))
  have h₂ : Integrable (fun x => |f x| ^ 2 + g x ^ 2) skyMeasure :=
    (int_sq hf.abs).add (int_sq hg)
  have he := integral_mono h₁ h₂ hy
  rw [integral_const_mul, integral_add (int_sq hf.abs) (int_sq hg)] at he
  have hid : (∫ x, g x ^ 2 ∂skyMeasure) = ∫ x, f x * h x ∂skyMeasure := energy_identity i hF
  change (∫ x, g x ^ 2 ∂skyMeasure) ≤ ∫ x, |f x| ^ 2 ∂skyMeasure
  linarith only [he, hid]

end

end NullPenrose.Uniformization.Calderon
