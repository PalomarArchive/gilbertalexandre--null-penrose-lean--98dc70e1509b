module

public import NullPenrose.ShearedComplete.AtomLipschitz

/-!
# Twice differentiating an integral across arbitrary intersecting graphs
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace Atom


namespace Segment

open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ → F}
  {p : E} {K : Set E} {R : ℝ} {L : ℝ≥0}

/-- Only finitely many exceptional affine times for each parameter. -/
def Off (f : E → ℝ → F) (p : E) (R : ℝ) : Prop :=
  ∃ D : Set ℝ, D.Finite ∧ ∀ t ∈ Ioc 0 R, t ∉ D → ContDiffAt ℝ 1 f.uncurry (p,t)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma fixed_lip (h : LipschitzOnWith L f.uncurry (K ×ˢ Icc (0:ℝ) R)) {s : ℝ}
    (hs : s ∈ Ioc 0 R) : LipschitzOnWith L (fun x => f x s) K := by
  have he := h.comp ((LipschitzWith.prodMk_right s).lipschitzOnWith (s := K))
    (fun _ hx => ⟨hx,hs.1.le,hs.2⟩)
  rw [mul_one] at he
  exact he


lemma Off.regular (h : Off f p R) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioc (0:ℝ) R), ContDiffAt ℝ 1 f.uncurry (p,t) := by
  obtain ⟨D,hD,hr⟩ := h
  have h₀ : ∀ᵐ t ∂(MeasureTheory.volume : Measure ℝ), t ∉ D :=
    ae_iff.mpr (by simp only [not_not]; exact hD.measure_zero MeasureTheory.volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae h₀] with t ht hn
  exact hr t ht hn

lemma Off.angular (h : Off f p R) :
    AEStronglyMeasurable (Tail.angular f p)
      (MeasureTheory.volume.restrict (Ioc (0:ℝ) R)) := by
  obtain ⟨D,hD,hr⟩ := h
  have h₀ : ∀ᵐ t ∂(MeasureTheory.volume : Measure ℝ), t ∉ D :=
    ae_iff.mpr (by simp only [not_not]; exact hD.measure_zero MeasureTheory.volume)
  have he : Ioc (0:ℝ) R =ᵐ[MeasureTheory.volume] Ioc (0:ℝ) R \ D := by
    filter_upwards [h₀] with t ht
    exact ⟨fun hv => ⟨hv,ht⟩,fun hv => hv.1⟩
  rw [Measure.restrict_congr_set he]
  apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioc.diff hD.measurableSet)
  intro t ht
  have hc := (Tail.angular_smooth (f := f) (n := 0) (p := p) (t := t)
    (by rw [zero_add]; exact hr _ ht.1 ht.2)).continuousAt
  exact (hc.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma integrable (h : LipschitzOnWith L f.uncurry (K ×ˢ Icc (0:ℝ) R)) (hp : p ∈ K) :
    IntegrableOn (f p) (Ioc 0 R) := by
  have hc : ContinuousOn (f p) (Icc 0 R) :=
    h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨hp,hs⟩)
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self


lemma derivative (hk : K ∈ 𝓝 p)
    (h : LipschitzOnWith L f.uncurry (K ×ˢ Icc (0:ℝ) R)) (ho : Off f p R) :
    HasFDerivAt (fun x => ∫ t in Ioc (0:ℝ) R, f x t)
      (∫ t in Ioc (0:ℝ) R, Tail.angular f p t) p := by
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => (L:ℝ)) hk
    (eventually_of_mem hk fun _ hx => (integrable h hx).1)
    (integrable h (mem_of_mem_nhds hk)) ho.angular ?_
      (integrableOn_const (s := Ioc (0:ℝ) R) measure_Ioc_lt_top.ne) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.nnabs_coe]
    exact fixed_lip h ht
  filter_upwards [ho.regular] with t ht
  exact ((ht.comp p (show ContDiffAt ℝ 1 (fun x => (x,t)) p by fun_prop)).differentiableAt
    one_ne_zero).hasFDerivAt

lemma continuous (hk : K ∈ 𝓝 p)
    (h : LipschitzOnWith L f.uncurry (K ×ˢ Icc (0:ℝ) R))
    (ho : ∀ q ∈ K, Off f q R) :
    ContinuousAt (fun x => ∫ t in Ioc (0:ℝ) R, Tail.angular f x t) p := by
  refine continuousAt_of_dominated (F := Tail.angular f) (bound := fun _ => (L:ℝ))
    (eventually_of_mem hk fun _ hq => (ho _ hq).angular) ?_
    (integrableOn_const (s := Ioc (0:ℝ) R) measure_Ioc_lt_top.ne) ?_
  · filter_upwards [interior_mem_nhds.mpr hk] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hq) (fixed_lip h ht)
  filter_upwards [(ho p (mem_of_mem_nhds hk)).regular] with t ht
  have hc := (Tail.angular_smooth (f := f) (n := 0) (p := p) (t := t)
    (by rw [zero_add]; exact ht)).continuousAt
  exact hc.comp (f := fun x => (x,t)) (continuousAt_id.prodMk continuousAt_const)


lemma smooth [FiniteDimensional ℝ E] (h : ∀ᶠ q in 𝓝 p,
    (∀ s ∈ Icc 0 R, First f.uncurry (q,s)) ∧ ∃ D : Set ℝ, D.Finite ∧
      ∀ s ∈ Ioc 0 R, s ∉ D → ContDiffAt ℝ 2 f.uncurry (q,s)) :
    ContDiffAt ℝ 2 (fun x => ∫ t in Ioc (0:ℝ) R, f x t) p := by
  obtain ⟨δ,hδ,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let K := Metric.closedBall p δ
  have hk : K ∈ 𝓝 p := Metric.closedBall_mem_nhds p hδ
  have hi := interior_mem_nhds.mpr hk
  have hc := (isCompact_closedBall p δ).prod (isCompact_Icc (a := 0) (b := R))
  obtain ⟨A,ha⟩ := NearLip.compact (φ := f.uncurry) hc
    (fun z hz => NearLip.smooth ((hK hz.1).1 z.2 hz.2).smooth)
  obtain ⟨B,hb⟩ := NearLip.compact (φ := (Tail.angular f).uncurry) hc
    (fun z hz => ((hK hz.1).1 z.2 hz.2).angular)
  have hf (q) (hq : q ∈ K) : Off f q R :=
    ⟨∅,finite_empty,fun s hs _ => ((hK hq).1 s ⟨hs.1.le,hs.2⟩).smooth⟩
  have hg (q) (hq : q ∈ K) : Off (Tail.angular f) q R := by
    obtain ⟨D,hd,he⟩ := (hK hq).2
    exact ⟨D,hd,fun s hs hn => Tail.angular_smooth (he s hs hn)⟩
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨fun q => ∫ t in Ioc (0:ℝ) R, Tail.angular f q t,⟨_,hi,fun q hq =>
    derivative (mem_interior_iff_mem_nhds.mp hq) ha (hf q (interior_subset hq))⟩,?_⟩
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
  refine ⟨fun q => ∫ t in Ioc (0:ℝ) R, Tail.angular (Tail.angular f) q t,
    ⟨_,hi,fun q hq => derivative (mem_interior_iff_mem_nhds.mp hq) hb
      (hg q (interior_subset hq))⟩,?_⟩
  exact contDiffAt_zero.mpr ⟨_,hi,fun q hq =>
    (continuous (mem_interior_iff_mem_nhds.mp hq) hb hg).continuousWithinAt⟩


lemma diff_eq [CompleteSpace F] [FiniteDimensional ℝ E] (h : ∀ᶠ q in 𝓝 p,
    ∀ s ∈ Icc 0 R, ContDiffAt ℝ 1 f.uncurry (q,s)) (v : E) :
    fderiv ℝ (fun x => ∫ t in Ioc (0:ℝ) R, f x t) p v =
      ∫ t in Ioc (0:ℝ) R, Tail.angular f p t v := by
  obtain ⟨δ,hδ,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have hk := Metric.closedBall_mem_nhds p hδ
  have hc := (isCompact_closedBall p δ).prod (isCompact_Icc (a := 0) (b := R))
  obtain ⟨A,ha⟩ := NearLip.compact (φ := f.uncurry) hc
    (fun z hz => NearLip.smooth (hK hz.1 z.2 hz.2))
  have hh := hK (mem_of_mem_nhds hk)
  have hd := derivative hk ha ⟨∅,finite_empty,fun t ht _ => hh t ⟨ht.1.le,ht.2⟩⟩
  have hi : IntegrableOn (Tail.angular f p) (Ioc 0 R) := by
    have hg : ContinuousOn (Tail.angular f p) (Icc 0 R) := by
      intro t ht
      have hu := (Tail.angular_smooth (f := f) (n := 0) (p := p) (t := t)
        (by rw [zero_add]; exact hh t ht)).continuousAt
      exact (hu.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact (hg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [hd.fderiv]
  exact ContinuousLinearMap.integral_apply hi v

end Segment

end Atom

end RN


end

end NullPenrose.ShearedFit
