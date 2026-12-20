module

public import NullPenrose.Uniformization.SobolevAngular
public import NullPenrose.Uniformization.SobolevNorm

/-!
# Radial differentiation in the Sobolev algebra

For a smooth field on a cylinder we prove continuity of the field
and its rotation derivatives with values in the continuous functions
of the sky. This implies continuity in the graph norm. The fundamental
theorem of calculus then lifts the radial derivative from pointwise
identities to a derivative in the Banach algebra itself.
-/

@[expose] public section

set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon
open scoped ContDiff

/-- Testing a curve by a separating family. Continuity of the proposed
derivative is in the strong norm. -/
theorem deriv_of_tests {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : ι → E →L[ℝ] F) (hL : ∀ u v, (∀ i, L i u = L i v) → u = v)
    {u v : ℝ → E} (hv : Continuous v)
    (hd : ∀ i t, HasDerivAt (fun r => L i (u r)) (L i (v t)) t) (t : ℝ) :
    HasDerivAt u (v t) t := by
  have he (r : ℝ) : (∫ y in (0:ℝ)..r, v y) = u r - u 0 := by
    apply hL
    intro i
    rw [← (L i).intervalIntegral_comp_comm (hv.intervalIntegrable _ _), map_sub]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd i y)
      (((L i).continuous.comp hv).intervalIntegrable _ _)
  have h : HasDerivAt (fun r => ∫ y in (0:ℝ)..r, v y) (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  exact (h.add_const (u 0)).congr_of_eventuallyEq (.of_forall fun r => by simp only [he, sub_add_cancel])

lemma W1.continuous_curve {p : Index} {F : ℝ → W1 p}
    (hs : Continuous (fun r => (F r).sf)) (hd : Continuous (fun r => (F r).D)) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro t
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp (hs.tendsto t)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp (hd.tendsto t)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_def, sub_sf, D_sub]
  simpa only [add_zero] using h₁.add h₂

lemma W1.deriv_curve {p : Index} {F G : ℝ → W1 p}
    (hG : Continuous G) (h : ∀ x t, HasDerivAt (fun r => F r x) (G t x) t) (t : ℝ) :
    HasDerivAt F (G t) t :=
  deriv_of_tests (fun x => (ContinuousMap.evalCLM ℝ x).comp W1.forget)
    (fun _ _ he => W1.ext he) hG h t

def slice (F : ℝ × V3 → ℝ) (r : ℝ) (v : V3) := F (r,v)

def radial (F : ℝ × V3 → ℝ) (q : ℝ × V3) := fderiv ℝ F q (1,0)

variable {F : ℝ × V3 → ℝ}

lemma slice_smooth (hF : ContDiff ℝ ∞ F) (r : ℝ) : ContDiff ℝ ∞ (slice F r) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

lemma radial_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (radial F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

lemma slice_hasDeriv (hF : ContDiff ℝ ∞ F) (r : ℝ) (v : V3) :
    HasDerivAt (fun t => slice F t v) (slice (radial F) r v) r :=
  ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r v))

lemma slice_rotation (hF : ContDiff ℝ ∞ F) (r : ℝ) (v : V3) (i : Fin 3) :
    rotD i (slice F r) v = fderiv ℝ F (r,v) (0,axis i v) := by
  let g (w : V3) := (r,w)
  have hg : HasFDerivAt g (ContinuousLinearMap.inr ℝ ℝ V3) v :=
    (hasFDerivAt_const r v (𝕜 := ℝ)).prodMk (hasFDerivAt_id v)
  change fderiv ℝ (F ∘ g) v _ = _
  rw [fderiv_comp v (hF.differentiable (by simp) _) hg.differentiableAt, hg.fderiv]
  rfl

def Smooth.atRadius (hF : ContDiff ℝ ∞ F) (r : ℝ) : Smooth :=
  ⟨slice F r, slice_smooth hF r⟩

lemma slice_cont (hF : ContDiff ℝ ∞ F) :
    Continuous (fun r => (Smooth.atRadius hF r).sf) :=
  (ContinuousMap.curry (⟨fun p => F (p.1, pt p.2),
    hF.continuous.comp (continuous_fst.prodMk (continuous_pt.comp continuous_snd))⟩ :
    C(ℝ × Sph, ℝ))).continuous

lemma slice_rotation_cont (hF : ContDiff ℝ ∞ F) (i : Fin 3) :
    Continuous (fun r => angular (Smooth.atRadius hF r).c1 i) := by
  have h : Continuous (fun p : ℝ × Sph => rotD i (slice F p.1) (pt p.2)) := by
    simp_rw [slice_rotation hF]
    exact ((hF.continuous_fderiv (by simp)).comp
      (continuous_fst.prodMk (continuous_pt.comp continuous_snd))).clm_apply
      (continuous_const.prodMk ((axis i).continuous.comp (continuous_pt.comp continuous_snd)))
  exact (ContinuousMap.curry (⟨_, h⟩ : C(ℝ × Sph, ℝ))).continuous

variable (p : Index)

def curve (hF : ContDiff ℝ ∞ F) (r : ℝ) : W1 p :=
  W1.ofGraph (graph_smooth p (Smooth.atRadius hF r))

lemma curve_cont (hF : ContDiff ℝ ∞ F) : Continuous (curve p hF) := by
  apply W1.continuous_curve (F := curve p hF) (slice_cont hF)
  rw [continuous_pi_iff]
  intro i
  simp only [curve, W1.ofGraph_D]
  exact (includeC p).continuous.comp (slice_rotation_cont hF i)

lemma curve_deriv (hF : ContDiff ℝ ∞ F) (r : ℝ) :
    HasDerivAt (curve p hF) (curve p (radial_smooth hF) r) r :=
  W1.deriv_curve (F := curve p hF) (curve_cont p (radial_smooth hF))
    (fun x t => slice_hasDeriv hF t (pt x)) r

def fromGraph (p : Index) : W1 p →L[ℝ] ScalarAt p :=
  (@Scalar.iso (alpha p) (scale p)).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma fromGraph_sf (u : W1 p) : values (fromGraph p u) = u.sf := by
  rw [← asGraph_sf]
  exact congrArg W1.sf ((@Scalar.toBase (alpha p) (scale p)).apply_symm_apply u)

lemma fromGraph_norm (u : W1 p) : ‖fromGraph p u‖ = ‖u‖ :=
  (@Scalar.iso (alpha p) (scale p)).symm.norm_map u

def evolution (hF : ContDiff ℝ ∞ F) (r : ℝ) := fromGraph p (curve p hF r)

lemma evolution_value (hF : ContDiff ℝ ∞ F) (r : ℝ) (x : Sph) :
    values (evolution p hF r) x = F (r,pt x) := by
  rw [evolution, fromGraph_sf]
  rfl

lemma evolution_cont (hF : ContDiff ℝ ∞ F) : Continuous (evolution p hF) :=
  (fromGraph p).continuous.comp (curve_cont p hF)

lemma evolution_deriv (hF : ContDiff ℝ ∞ F) (r : ℝ) :
    HasDerivAt (evolution p hF) (evolution p (radial_smooth hF) r) r :=
  (fromGraph p).hasFDerivAt.comp_hasDerivAt r (curve_deriv p hF r)

/-- Size in the usual rotational Sobolev norm. -/
def size (hF : ContDiff ℝ ∞ F) (r : ℝ) :=
  ‖includeC p (Smooth.atRadius hF r).sf‖ + ‖gradient p (Smooth.atRadius hF r).c1‖

lemma size_nonneg (hF : ContDiff ℝ ∞ F) (r : ℝ) : 0 ≤ size p hF r :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma evolution_norm (hF : ContDiff ℝ ∞ F) (r : ℝ) :
    ‖evolution p hF r‖ ≤ (1 + 2 * morreyCost p) * size p hF r := by
  rw [evolution, fromGraph_norm, curve, W1.norm_def, W1.ofGraph_D, W1.ofGraph_sf]
  exact (graph_smooth p (Smooth.atRadius hF r)).norm_bound

end

end NullPenrose.Uniformization.Sobolev
