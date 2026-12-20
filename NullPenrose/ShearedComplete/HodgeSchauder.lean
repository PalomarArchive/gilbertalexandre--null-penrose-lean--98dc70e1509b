module

public import NullPenrose.Potential.SphereSchauderBootstrap

/-!
# The coupled Hodge fixed-point bootstrap

For a general coframe both the divergence and the curl source depend on the field.
Work with the pair of scalar Green fields before applying the pointwise cross product.
The three rotational derivatives of this pair are Hölder by the scalar commutator.
The chain rule then upgrades both coupled sources simultaneously.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology Function Matrix
open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder

abbrev Bundle := Fit.E3 × Fit.E3 × Fit.E3

/-- The common argument of both nonlinear sources. -/
def jet (f g : SF) (x : Fit.E3) : Bundle := (x, greenE f x, greenE g x)

lemma jet_holder (f g : SF) : IsHolder fun y : Sph => jet f g y := by
  simp only [jet, greenE_sph]
  exact isHolder_coe.prodMk ((isHolder_greenOp _).prodMk (isHolder_greenOp _))

lemma jet_range (f g : SF) : ∃ K : Set Bundle,
    IsCompact K ∧ Convex ℝ K ∧ ∀ y : Sph, jet f g y ∈ K := by
  obtain ⟨M, _, hM⟩ := (jet_holder f g).bounded
  exact ⟨Metric.closedBall 0 M, isCompact_closedBall _ _, convex_closedBall _ _,
    fun y => mem_closedBall_zero_iff.mpr (hM y)⟩

/-- A source is a smooth function of the point and the two Green fields. -/
def Composed (f g s : SF) : Prop :=
  ∃ Ψ : Bundle → ℝ, ContDiff ℝ 2 Ψ ∧ ∀ y : Sph, s y = Ψ (jet f g y)

variable {f g s : SF}

lemma composed_of_hodge {Ψ : Fit.E3 × Fit.E3 → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hs : ∀ y : Sph, s y = Ψ ((y : Fit.E3), hodgeOp (f, g) y)) : Composed f g s := by
  refine ⟨fun p => Ψ (p.1, p.2.1 + crossE p.1 p.2.2), ?_, ?_⟩
  · have hc : ContDiff ℝ 2 fun p : Bundle => crossE p.1 p.2.2 :=
      PiLp.contDiff_toLp.comp (crossBL.isBoundedBilinearMap.contDiff.comp
        ((PiLp.contDiff_ofLp.comp contDiff_fst).prodMk
          (PiLp.contDiff_ofLp.comp (contDiff_snd.comp contDiff_snd))))
    exact hΨ.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).add hc))
  · intro y
    simp only [hs y, jet, greenE_sph, hodgeOp_apply]

lemma Composed.holder (h : Composed f g s) : IsHolder s := by
  obtain ⟨Ψ, hΨ, hs⟩ := h
  obtain ⟨K, hK, hv, hm⟩ := jet_range f g
  rw [show ⇑s = _ from funext hs]
  exact (jet_holder f g).comp_contDiff (hΨ.of_le (by norm_num)) hK hv hm

lemma jet_C1 (hf : Composed f g f) (hg : Composed f g g) :
    ContDiffOn ℝ 1 (jet f g) {x | x ≠ 0} := by
  obtain ⟨_, hF, hf'⟩ := hf.holder
  obtain ⟨_, hG, hg'⟩ := hg.holder
  exact contDiffOn_id.prodMk ((contDiffOn_greenE hf' hF).prodMk (contDiffOn_greenE hg' hG))

def source (f g : SF) (Ψ : Bundle → ℝ) (x : Fit.E3) := chiE x * Ψ (jet f g x)

lemma source_C1 (hc : ContDiffOn ℝ 1 (jet f g) {x | x ≠ 0})
    {Ψ : Bundle → ℝ} (hΨ : ContDiff ℝ 2 Ψ) : ContDiff ℝ 1 (source f g Ψ) := by
  refine contDiff_of_contDiffOn_ne ?_ ?_
  · exact (contDiff_chiE (k := 1)).contDiffOn.mul ((hΨ.of_le (by norm_num)).comp_contDiffOn hc)
  · filter_upwards [chiE_eventually_zero] with x hx
    simp only [source, hx, zero_mul]

lemma Composed.extension (h : Composed f g s)
    (hc : ContDiffOn ℝ 1 (jet f g) {x | x ≠ 0}) :
    ∃ F : Fit.E3 → ℝ, ∃ hF : ContDiff ℝ 1 F, traceE F hF.continuous = s := by
  obtain ⟨Ψ, hΨ, hs⟩ := h
  refine ⟨source f g Ψ, source_C1 hc hΨ, ContinuousMap.ext fun y => ?_⟩
  simp only [traceE_apply, source, chiE_sph, one_mul, hs]

lemma Composed.rot_holder (h : Composed f g s)
    (hc : ContDiffOn ℝ 1 (jet f g) {x | x ≠ 0}) (i : Fin 3) :
    IsHolder fun y : Sph => fderiv ℝ (greenE s) y (Om i y) := by
  obtain ⟨F, hF, rfl⟩ := h.extension hc
  exact (greenOp_C1_holder_of_C1 hF).2 i

set_option synthInstance.maxHeartbeats 80000 in
lemma jet_rot_holder (hf : Composed f g f) (hg : Composed f g g) (i : Fin 3) :
    IsHolder fun y : Sph => fderiv ℝ (jet f g) y (Om i y) := by
  have hc := jet_C1 hf hg
  have hE (y : Sph) :
      fderiv ℝ (jet f g) y (Om i y) = (Om i y,
        fderiv ℝ (greenE f) y (Om i y), fderiv ℝ (greenE g) y (Om i y)) := by
    have hd := (hc.contDiffAt (isOpen_ne_zero.mem_nhds (sph_ne_zero y))).differentiableAt
      one_ne_zero
    have hdF : DifferentiableAt ℝ (greenE f) y := hd.snd.fst
    have hdG : DifferentiableAt ℝ (greenE g) y := hd.snd.snd
    have hh := (hasFDerivAt_id (y : Fit.E3)).prodMk (hdF.hasFDerivAt.prodMk hdG.hasFDerivAt)
    change HasFDerivAt (jet f g) _ (y : Fit.E3) at hh
    rw [hh.fderiv]
    rfl
  simp_rw [hE]
  exact (isHolder_coe.clm (Om i)).prodMk
    ((hf.rot_holder hc i).prodMk (hg.rot_holder hc i))

lemma Composed.green_C2 (h : Composed f g s) (hf : Composed f g f) (hg : Composed f g g) :
    ContDiff ℝ 2 (greenV s) := by
  obtain ⟨Ψ, hΨ, hs⟩ := h
  have hc := jet_C1 hf hg
  have hF := source_C1 hc hΨ
  have htrace : traceE (source f g Ψ) hF.continuous = s :=
    ContinuousMap.ext fun y => by simp only [traceE_apply, source, chiE_sph, one_mul, hs]
  have hrot : ∀ i, IsHolder (dTrace (rotFam i) (source f g Ψ) hF) := by
    intro i
    obtain ⟨K, hK, hv, hm⟩ := jet_range f g
    have ha : IsHolder fun y : Sph => fderiv ℝ Ψ (jet f g y) :=
      (jet_holder f g).comp_contDiff (hΨ.fderiv_right (m := 1) (by norm_num)) hK hv hm
    have he : ⇑(dTrace (rotFam i) (source f g Ψ) hF) = fun y : Sph =>
        fderiv ℝ Ψ (jet f g y) (fderiv ℝ (jet f g) y (Om i y)) := by
      funext y
      rw [dTrace_apply]
      have hd := (hc.contDiffAt (isOpen_ne_zero.mem_nhds (sph_ne_zero y))).differentiableAt
        one_ne_zero
      have he : source f g Ψ =ᶠ[𝓝 (y : Fit.E3)] Ψ ∘ jet f g := by
        filter_upwards [chiE_eventually_one y] with x hx
        simp only [source, hx, one_mul, Function.comp_apply]
      rw [he.fderiv_eq, fderiv_comp _ ((hΨ.differentiable (by norm_num)) _) hd]
      rfl
    rw [he]
    exact ha.apply (jet_rot_holder hf hg i)
  choose H hH0 hHH using hrot
  have h2 := contDiffOn_greenE_two hF hHH hH0
  rw [htrace] at h2
  exact contDiff_greenV h2

/-- A coupled Hodge fixed point has a twice differentiable ambient representative and
solves the divergence and curl equations at every point. -/
theorem hodge_bootstrap (hf : Composed f g f) (hg : Composed f g g) :
    ∃ b : V3 → V3, ContDiff ℝ 2 b ∧ (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) ∧
      (∀ y : Sph, WithLp.toLp 2 (b (pt y)) = hodgeOp (f, g) y) ∧
      (∀ θ φ, divS b θ φ = f (skyPt (θ, φ)) - avg f) ∧
      ∀ θ φ, curlS b θ φ = g (skyPt (θ, φ)) - avg g := by
  have hf2 := hf.green_C2 hf hg
  have hg2 := hg.green_C2 hf hg
  have hf1 : ContDiff ℝ 1 (greenV f) := hf2.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 (greenV g) := hg2.of_le (by norm_num)
  refine ⟨fun x => greenV f x + x ⨯₃ greenV g x, hf2.add (contDiff_cross_field hg2),
    fun x hx => ?_, fun x => ?_, fun θ φ => ?_, fun θ φ => ?_⟩
  · rw [add_dotProduct, greenV_tangent f x hx, cross_self_dot, add_zero]
  · rw [WithLp.toLp_add, greenV_trace, hodgeOp_apply, greenV_pt]
    rfl
  · rw [divS_add hf1 (contDiff_cross_field hg1),
      divS_eq_of_trace_greenOp hf1 (greenV_tangent f) (greenV_trace f),
      divS_cross_field hg1, curlS_eq_of_trace_greenOp hg1 (greenV_tangent g) (greenV_trace g),
      neg_zero, add_zero]
  · rw [curlS_add hf1 (contDiff_cross_field hg1),
      curlS_eq_of_trace_greenOp hf1 (greenV_tangent f) (greenV_trace f), curlS_cross_field hg1,
      divS_eq_of_trace_greenOp hg1 (greenV_tangent g) (greenV_trace g),
      greenV_tangent g _ (nVec_dot_self θ φ), mul_zero, sub_zero, zero_add]

end

end NullPenrose.ShearedFit
