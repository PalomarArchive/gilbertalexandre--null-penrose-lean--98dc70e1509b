module

public import NullPenrose.Characteristic.QuasilinearUpperFrame

/-!
# Affine generator equations in the new coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.TransverseFamily Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open scoped Matrix.Norms.Operator

variable {g : Spacetime → Mat} {x : Plane} {L R : LegJet Spacetime}
  {z : Parameters} {s : Face} {U : Slice → Spacetime} {i : Bool}

open GaugeData.Leg NullPenrose.Curvature

theorem change_column {p : Spacetime} (hd : DifferentiableAt ℝ U (fromChart p)) (k : Slot) :
    jacMat (change U) p *ᵥ Pi.single k 1 = fderiv ℝ U (fromChart p) (axis k) := by
  funext j
  rw [mulVec_single_one]
  change jacMat (change U) p j k = _
  rw [change,jacMat_apply_eq (hd.comp p fromChart.differentiableAt),
    fderiv_comp _ hd fromChart.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv,chart_axis]

theorem second_symm {p : Slice} (h : ContDiffAt ℝ ∞ U p) (u v : Slice) :
    fderiv ℝ (fun q => fderiv ℝ U q u) p v =
      fderiv ℝ (fun q => fderiv ℝ U q v) p u := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hh (w : Slice) :=
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p (𝕜 := ℝ))).fderiv
  rw [hh,hh]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

theorem mixed {U : Slice → Spacetime} (h : ∀ᶠ y in 𝓝 z, Represents U s L y) :
    fderiv ℝ (fun q => fderiv ℝ U q (axis s.t)) (s.includeLeg z) (axis s.n) =
      fderiv ℝ L.normal z (1,0) := by
  have hs := h.self_of_nhds.smooth
  let W := fun q => fderiv ℝ U q (axis s.n)
  have he : W ∘ s.includeLeg =ᶠ[𝓝 z] L.normal := h.mono fun _ hy => hy.normal
  have hd : ContDiffAt ℝ ∞ W (s.includeLeg z) :=
    (hs.fderiv_right (by simp)).clm_apply contDiffAt_const
  rw [second_symm hs,← he.fderiv_eq,fderiv_comp _ (hd.differentiableAt (by simp))
    s.includeLeg.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv,s.include_tangent]


theorem affine (h : ∀ᶠ y in 𝓝 z, Represents U s L y)
    (hg : Gauge.Regular g (L.point z)) (hl : L.Smooth z)
    (hn : ∀ᶠ y in 𝓝 z, pair (g (L.point y)) (L.tangent y) (L.normal y) = -1)
    (ha : HasDerivAt (fun t => L.tangent (t,z.2))
      (-transport g (L.point z) (L.tangent z) (L.tangent z)) z.1) :
    pdM (pullMetric (change U) g) (toChart (s.includeLeg z)) s.n s.t s.t = 0 := by
  have hd := geodesic_pair_deriv (g := g) (γ := fun t => L.point (t,z.2)) (t := z.1)
    (W := fun t => L.tangent (t,z.2)) (Z := fun t => L.normal (t,z.2)) hg
    (LegJet.along hl.point) ha (LegJet.along hl.normal)
  have hh : Tendsto (fun t => (t,z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have he := hd.unique ((hasDerivAt_const _ (-1:ℝ)).congr_of_eventuallyEq (hh.eventually hn))
  let p := toChart (s.includeLeg z)
  let r := fun t : ℝ => fromChart (Function.update p s.n t)
  have hr : HasDerivAt r (axis s.n) (p s.n) := by
    rw [← chart_axis]
    exact fromChart.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_update _ _ _)
  have hq : r (p s.n) = s.includeLeg z := by simp only [r,p,Function.update_eq_self,from_to]
  have hs : ContDiffAt ℝ ∞ U (r (p s.n)) := hq.symm ▸ h.self_of_nhds.smooth
  have hp : (U ∘ r) (p s.n) = L.point z := by
    rw [Function.comp_apply,hq]
    exact h.self_of_nhds.trace.eq_of_nhds
  let W := fun q => fderiv ℝ U q (axis s.t)
  have hw : ContDiffAt ℝ ∞ W (r (p s.n)) :=
    (hs.fderiv_right (by simp)).clm_apply contDiffAt_const
  have ht : (W ∘ r) (p s.n) = L.tangent z := by
    rw [Function.comp_apply,hq,← h.self_of_nhds.generator,h.self_of_nhds.column]
  have hγ := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hr
  have hW := (hw.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hr
  rw [hq,h.self_of_nhds.normal] at hγ
  rw [hq,show fderiv ℝ W (s.includeLeg z) (axis s.n) = _ from mixed h] at hW
  have he' := energy_deriv (g := g) (hp.symm ▸ hg) hγ hW
  rw [hp,ht,he,mul_zero] at he'
  apply HasDerivAt.deriv
  refine he'.congr_of_eventuallyEq ?_
  filter_upwards [hr.continuousAt.tendsto.eventually
    ((hs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with t ht'
  change Rechart.pull (jacMat (change U) (Function.update p s.n t))
    (g (U (r t))) s.t s.t = _
  rw [pull_entry,change_column (ht'.differentiableAt one_ne_zero)]
  rfl

end NullPenrose.Characteristic.Goursat.Crossing.Upper
