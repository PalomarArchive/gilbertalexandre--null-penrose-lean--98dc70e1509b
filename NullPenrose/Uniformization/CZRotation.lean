module

public import NullPenrose.Uniformization.CZStrong
public import NullPenrose.Potential.SphereSchauderBootstrap

/-!
# Rotation derivatives and the scalar Green field

The generator fields span the tangent space and are skew under
integration in the probability measure. The derivative of a Green
field in a rotation direction equals the rotated field plus the
Green field of the corresponding scalar rotation derivative.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Calderon

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder

abbrev axis (i : Fin 3) := (rotFam i).A

/-- Ambient rotation derivative. -/
def rotD (i : Fin 3) (F : V3 → ℝ) (v : V3) : ℝ := fderiv ℝ F v (axis i v)

variable {F H : V3 → ℝ} {i : Fin 3}

lemma rotD_cont (i : Fin 3) (hF : ContDiff ℝ 1 F) : Continuous (rotD i F) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply (axis i).continuous

lemma rotD_smooth (i : Fin 3) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (rotD i F) :=
  (hF.fderiv_right (by simp)).clm_apply (axis i).contDiff

lemma rotD_mul (i : Fin 3) (hF : ContDiff ℝ 1 F) (hH : ContDiff ℝ 1 H) (v : V3) :
    rotD i (F * H) v = rotD i F v * H v + F v * rotD i H v := by
  unfold rotD
  rw [((hF.differentiable one_ne_zero v).hasFDerivAt.mul
    (hH.differentiable one_ne_zero v).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma rotD_add (i : Fin 3) (hF : ContDiff ℝ 1 F) (hH : ContDiff ℝ 1 H) (v : V3) :
    rotD i (F + H) v = rotD i F v + rotD i H v := by
  unfold rotD
  rw [((hF.differentiable one_ne_zero v).hasFDerivAt.add
    (hH.differentiable one_ne_zero v).hasFDerivAt).fderiv]
  rfl

lemma rotD_smul (i : Fin 3) (hF : ContDiff ℝ 1 F) (c : ℝ) (v : V3) :
    rotD i (c • F) v = c * rotD i F v := by
  unfold rotD
  rw [((hF.differentiable one_ne_zero v).hasFDerivAt.const_smul c).fderiv]
  rfl

lemma axis_perp (i : Fin 3) (v : V3) : axis i v ⬝ᵥ v = 0 :=
  skew_self (rotFam i).hskew v

lemma om_norm (i : Fin 3) (v : Fit.E3) : ‖Om i v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← dotE_eq_inner, ← dotE_eq_inner]
  unfold dotE
  fin_cases i <;> simp [ofLp_Om0, ofLp_Om1, ofLp_Om2, dot3] <;>
    nlinarith [sq_nonneg (WithLp.ofLp v 0), sq_nonneg (WithLp.ofLp v 1),
      sq_nonneg (WithLp.ofLp v 2)]

lemma om_unit_le (i : Fin 3) (x : Sph) : ‖Om i x‖ ≤ 1 := (om_norm i _).trans_eq (norm_sph x)

lemma rotD_mean (i : Fin 3) (hF : ContDiff ℝ 1 F) :
    ∫ x, rotD i F (pt x) ∂skyMeasure = 0 := by
  erw [integral_skyMeasure ((rotD_cont i hF).comp continuous_pt).aestronglyMeasurable]
  simpa only [(rotFam i).hR0, comp_apply, pt_skyPt, rotD, axis] using (rotFam i).integral_fderiv_rot hF 0

/-- Skew integration of the angular derivative with no boundary term. -/
theorem rotD_skew (i : Fin 3) (hF : ContDiff ℝ 1 F) (hH : ContDiff ℝ 1 H) :
    (∫ x, rotD i F (pt x) * H (pt x) ∂skyMeasure) =
      -∫ x, F (pt x) * rotD i H (pt x) ∂skyMeasure := by
  have h := rotD_mean i (F := F * H) (hF.mul hH)
  simp only [rotD_mul i hF hH] at h
  erw [integral_add (int_cont (((rotD_cont i hF).mul hH.continuous).comp continuous_pt))
    (int_cont ((hF.continuous.mul (rotD_cont i hH)).comp continuous_pt))] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Green field applied to the angular derivative. -/
def rise (i : Fin 3) (hF : ContDiff ℝ 1 F) : Fld :=
  greenOp (trace (rotD i F) (rotD_cont i hF))

lemma rise_tan (i : Fin 3) (hF : ContDiff ℝ 1 F) (x : Sph) :
    ofLpL (rise i hF x) ⬝ᵥ pt x = 0 := greenOp_tangent _ _

lemma trace_composed (hF : ContDiff ℝ 1 F) :
    traceE (F ∘ ofLpL) (hF.continuous.comp ofLpL.continuous) = trace F hF.continuous := rfl

lemma dTrace_composed (i : Fin 3) (hF : ContDiff ℝ 1 F) :
    dTrace (rotFam i) (F ∘ ofLpL) (hF.comp ofLpL.contDiff) =
      trace (rotD i F) (rotD_cont i hF) := by
  ext x
  rw [dTrace_apply, fderiv_comp _ (hF.differentiable one_ne_zero _)
    ofLpL.differentiableAt, ofLpL.fderiv]
  rfl

lemma green_differentiable (hF : ContDiff ℝ 1 F) (x : Sph) :
    DifferentiableAt ℝ (greenE (trace F hF.continuous)) (x:Fit.E3) := by
  obtain ⟨_, hH, h⟩ := exists_holderHalf_traceE (hF.comp ofLpL.contDiff)
  have hc := greenOp_C1_of_holder h hH
  exact (hc.contDiffAt (isOpen_ne.mem_nhds (sph_ne_zero x))).differentiableAt one_ne_zero

theorem rise_eq (i : Fin 3) (hF : ContDiff ℝ 1 F) (x : Sph) :
    fderiv ℝ (greenE (trace F hF.continuous)) (x:Fit.E3) (Om i x) =
      Om i (greenOp (trace F hF.continuous) x) + rise i hF x := by
  have h := fderiv_greenE_rot (rotFam i) (hF.comp ofLpL.contDiff) x (green_differentiable hF x)
  rw [dTrace_composed i hF] at h
  exact h

/-- Transfer a rotation derivative between the two ambient norms. -/
lemma extension_derivative {B : V3 → V3} {G : Fit.E3 → Fit.E3}
    (h : ∀ x : Sph, B (pt x) = ofLpL (G x)) (i : Fin 3) (x : Sph)
    (hB : DifferentiableAt ℝ B (pt x)) (hG : DifferentiableAt ℝ G (x:Fit.E3)) :
    fderiv ℝ B (pt x) (axis i (pt x)) =
      ofLpL (fderiv ℝ G (x:Fit.E3) (Om i x)) := by
  let R := rotFam i
  have he (t : ℝ) : B (R.R t (pt x)) = ofLpL (G (liftE (R.R t) x)) :=
    h ((SkyRot.ofFam R t).map x)
  have hd : HasDerivAt (fun t => B (R.R t (pt x)))
      (fderiv ℝ B (pt x) (R.A (pt x))) 0 := by
    have h₀ : DifferentiableAt ℝ B (R.R 0 (pt x)) := by rw [R.hR0]; exact hB
    have h' := h₀.hasFDerivAt.comp_hasDerivAt 0 (R.hR 0 (pt x))
    rw [R.hR0, R.hR0] at h'
    exact h'
  have h₀ : DifferentiableAt ℝ G (liftE (R.R 0) x) := by rw [liftE_R0]; exact hG
  have h' := h₀.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_liftE R 0 x)
  rw [liftE_R0, liftE_R0] at h'
  simp only [he] at hd
  exact hd.unique (ofLpL.hasFDerivAt.comp_hasDerivAt 0 h')

theorem rise_ext (i : Fin 3) (hF : ContDiff ℝ 1 F) (x : Sph) :
    fderiv ℝ (greenExt (trace F hF.continuous)) (pt x) (axis i (pt x)) =
      axis i (greenExt (trace F hF.continuous) (pt x)) + ofLpL (rise i hF x) := by
  let f := trace F hF.continuous
  have he (y : Sph) : greenExt f (pt y) = ofLpL (greenE f y) := by
    rw [greenExt_pt, greenE_sph]
    rfl
  have hB := contDiff_greenExt F (k := 1) hF
  rw [extension_derivative he i x (hB.differentiable one_ne_zero _) (green_differentiable hF x)]
  rw [rise_eq i hF, map_add, greenExt_pt]
  rfl

end

end NullPenrose.Uniformization.Calderon
