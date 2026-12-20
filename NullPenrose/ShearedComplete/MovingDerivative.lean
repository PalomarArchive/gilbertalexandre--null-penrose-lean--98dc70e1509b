module

public import NullPenrose.ShearedComplete.RaySmooth

/-!
# Moving integrals with zero trace at the endpoint

Only local joint smoothness along the actual integration segment is used. This
avoids extending the comparison ray to arbitrary negative parameter values.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ → ℝ} {T : E → ℝ} {x : E}

lemma segment_integrable {a b : ℝ} (hf : ∀ s ∈ uIcc a b, ContDiffAt ℝ 2 f.uncurry (x,s)) :
    IntervalIntegrable (f x) volume a b := by
  refine ContinuousOn.intervalIntegrable fun s hs => ?_
  exact ((hf s hs).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma endpoint_partial (hf : ∀ s ∈ uIcc 0 (T x), ContDiffAt ℝ 2 f.uncurry (x,s))
    (h0 : f x (T x) = 0) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, f x s) 0 (T x) := by
  have h : ContDiffAt ℝ 2 (f x) (T x) :=
    (hf _ right_mem_uIcc).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have ho : IsOpen {s : ℝ | ContDiffAt ℝ 2 (f x) s} :=
    isOpen_iff_mem_nhds.mpr fun s (hs : ContDiffAt ℝ 2 (f x) s) => hs.eventually (by norm_num)
  refine (intervalIntegral.integral_hasDerivAt_right (segment_integrable hf)
    (ContinuousAt.stronglyMeasurableAtFilter ho
      (fun t (ht : ContDiffAt ℝ 2 (f x) t) => ht.continuousAt) _ h) h.continuousAt).congr_deriv h0

lemma segment_diff_integrable {a b : ℝ}
    (hf : ∀ s ∈ uIcc a b, ContDiffAt ℝ 2 f.uncurry (x,s)) :
    IntervalIntegrable (fun s => fderiv ℝ (fun z => f z s) x) volume a b := by
  refine ContinuousOn.intervalIntegrable fun s hs => ?_
  have h : ContDiffAt ℝ 2 (uncurry fun t z => f z t) (s,x) :=
    (hf s hs).comp (s,x) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (h.fderiv (m := 1) (contDiffAt_const (c := x)) (by norm_num)).continuousAt.continuousWithinAt

/-- Differentiate the moving integral at a point where the endpoint contribution
vanishes. The integrand is differentiated at fixed affine parameter. -/
lemma derivative_segment (hT : DifferentiableAt ℝ T x)
    (hf : ∀ s ∈ uIcc 0 (T x), ContDiffAt ℝ 2 f.uncurry (x,s))
    (h0 : f x (T x) = 0) (q : E) :
    fderiv ℝ (fun z => ∫ s in (0:ℝ)..T z, f z s) x q =
      ∫ s in (0:ℝ)..T x, fderiv ℝ (fun z => f z s) x q := by
  let H (p : E × ℝ) := ∫ s in (0:ℝ)..p.2, f p.1 s
  have hH : ContDiffAt ℝ 2 H (x,T x) := by
    apply smooth_primitive (f := fun p => f p.1) contDiffAt_const contDiffAt_snd
    intro s hs
    exact (hf s hs).comp ((x,T x),s) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h := (hH.differentiableAt (by norm_num)).hasFDerivAt
  have hu := h.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hT.hasFDerivAt)
  have ht := (h.comp (T x) (hasFDerivAt_prodMk_right x (T x))).unique
    (endpoint_partial hf h0).hasFDerivAt
  obtain ⟨U, hU, hx, hc⟩ := smooth_tube hf
  have hv := h.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (T x))
  have hw := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hU.mem_nhds hx) (hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have hp := hw.unique hv
  have ht' (t : ℝ) : fderiv ℝ H (x,T x) (0,t) = 0 := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ => L t) ht
  rw [← ContinuousLinearMap.intervalIntegral_apply (segment_diff_integrable hf), hp]
  change fderiv ℝ (H ∘ fun z => (id z,T z)) x q = _
  rw [hu.fderiv]
  change fderiv ℝ H (x,T x) (q,fderiv ℝ T x q) = fderiv ℝ H (x,T x) (q,0)
  rw [show (q,fderiv ℝ T x q) = (q,(0:ℝ)) + (0,fderiv ℝ T x q) by simp,
    map_add, ht', add_zero]


end

end NullPenrose.ShearedFit
