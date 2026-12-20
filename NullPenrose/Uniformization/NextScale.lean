module

public import NullPenrose.Uniformization.DifferentiatedSpace

/-!
# Differentiation of Green potentials at every Hölder order

The three rotations span each tangent plane. Moving a rotational
derivative through the Green integral gives a fixed infinitesimal
rotation of the output plus the Green operator on the rotated source.
The resulting identity increases the regularity of the derivative
without requiring density of smooth functions in a Hölder norm.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Filter Topology Set Angular
open NullPenrose.Fit NullPenrose.SphereGreenOperator NullPenrose.Potential
open NullPenrose.Potential.Schauder NullPenrose.SphereCalculus

variable {e : Exponent} [s : FunctionScale e]

namespace OneMore

variable {f : SF}

/-- The value gains a derivative in the given function space. -/
theorem green (hf : Regular f) (L : Fit.E3 →L[ℝ] ℝ) :
    OneMore (fun x => L (greenOp f x)) := by
  obtain ⟨H, hH, hp⟩ := hf.power
  have hc := Power.smooth (f := f) hp hH
  have he : (fun x : Sph => L (greenOp f x)) =
      fun x : Sph => (L ∘ greenE f) x := by
    simp only [Function.comp_apply, greenE_sph]
  rw [he]
  refine of_trace (L.contDiff.comp_contDiffOn hc) (by rw [← he]; exact hf.value L) ?_
  intro v
  have hd (x : Sph) : fderiv ℝ (L ∘ greenE f) x v = L (fderiv ℝ (greenE f) x v) := by
    have hd' := (hc.contDiffAt (isOpen_ne_zero.mem_nhds (sph_ne_zero x))).differentiableAt
      one_ne_zero
    rw [fderiv_comp _ L.differentiableAt hd', L.hasFDerivAt.fderiv]
    rfl
  simp_rw [hd]
  exact hf.derivative L v

/-- A smooth cutoff near the origin converts an angular function to an
ambient `C¹` function and leaves all rotational derivatives unchanged. -/
lemma ambient_trace (hf : OneMore f) :
    ∃ F : Fit.E3 → ℝ, ∃ hF : ContDiff ℝ 1 F,
      traceE F hF.continuous = f ∧ ∀ i, Regular (dTrace (rotFam i) F hF) := by
  let F := chiE * extend f
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_of_contDiffOn_ne (contDiff_chiE.contDiffOn.mul hf.c1) ?_
    filter_upwards [chiE_eventually_zero] with p hp
    simp [F, hp]
  refine ⟨F, hF, ContinuousMap.ext fun x => ?_, fun i => ?_⟩
  · simp [traceE_apply, F, chiE_sph]
  · have he (x : Sph) : dTrace (rotFam i) F hF x =
        fderiv ℝ (extend f) x (Om i x) := by
      have h : F =ᶠ[𝓝 (x:Fit.E3)] extend f := by
        filter_upwards [chiE_eventually_one x] with p hp
        simp [F, hp]
      rw [dTrace_apply, h.fderiv_eq]
      rfl
    rw [funext he]
    exact hf.varying (Om i)

/-- Differentiating first in rotational directions avoids a loss of a
derivative when recovering the higher regularity of the full gradient. -/
theorem green_derivative (hf : OneMore f) (L : Fit.E3 →L[ℝ] ℝ) (v : Fit.E3) :
    OneMore (fun x => L (fderiv ℝ (greenE f) x v)) := by
  obtain ⟨F, hF, ht, hd⟩ := hf.ambient_trace
  obtain ⟨H, hH, hp⟩ := hf.val.power
  have hdif (x : Sph) : DifferentiableAt ℝ (greenE f) x :=
    ((Power.derivative (f := f) hp hH).1 _ (sph_ne_zero x)).differentiableAt
  have hrot (i : Fin 3) (x : Sph) :
      fderiv ℝ (greenE f) x (Om i x) =
        Om i (greenOp f x) + greenOp (dTrace (rotFam i) F hF) x := by
    have h := hdif x
    rw [← ht] at h ⊢
    exact fderiv_greenE_rot (rotFam i) hF x h
  have he (x : Sph) : L (fderiv ℝ (greenE f) x v) =
      ∑ i, inner ℝ v (Om i x) *
        ((L.comp (Om i)) (greenOp f x) + L (greenOp (dTrace (rotFam i) F hF) x)) := by
    rw [fderiv_greenE_eq (sph_ne_zero x) (by rw [radE_sph]; exact hdif x)]
    simp only [radE_sph, hrot, norm_sph, one_pow, inv_one, one_smul, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_sum,
      map_smul, map_add, smul_eq_mul, ContinuousLinearMap.comp_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [funext he]
  exact sum _ fun i =>
    (coord ((innerSL ℝ v).comp (Om i))).mul
      ((green hf.val (L.comp (Om i))).add (green (hd i) L))

end OneMore

/-- Raise the differentiability order without changing the Hölder exponent. -/
@[instance_reducible] def FunctionScale.next : FunctionScale e where
  Base := Higher
  embed := Higher.embed
  inj := fun _ _ h => Higher.ext fun x => DFunLike.congr_fun h x
  bounded f := f.value.sf_le_norm.trans f.value_le
  power f := f.value.regular.power
  coord L := ⟨Higher.ofMore _ (OneMore.coord L), fun _ => rfl⟩
  value f L := ⟨Higher.ofMore _ (OneMore.green (f := f.value.sf) f.value.regular L), fun _ => rfl⟩
  derivative f L v :=
    ⟨Higher.ofMore _ (OneMore.green_derivative (f := f.value.sf) f.more L v), fun _ => rfl⟩

lemma next_iff (f : Sph → ℝ) : @Regular e (@FunctionScale.next e s) f ↔ OneMore f := by
  constructor
  · rintro ⟨g, hg⟩
    rw [← funext hg]
    exact Higher.more g
  · intro h
    exact ⟨Higher.ofMore _ h, fun _ => rfl⟩

/-- The real `C^{k,a}` Banach algebras in spherical coordinates free of
polar singularities. -/
@[instance_reducible] def classicalScale (a : Exponent) : ℕ → FunctionScale a
  | 0 => HolderSpace.scale a
  | k + 1 => @FunctionScale.next a (classicalScale a k)

end

end NullPenrose.Uniformization
