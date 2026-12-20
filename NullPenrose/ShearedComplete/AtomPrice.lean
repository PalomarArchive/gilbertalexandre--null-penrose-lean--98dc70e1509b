module

public import NullPenrose.ShearedComplete.AtomKinetic

/-!
# Integrability of the complete price without matching matter traces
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


namespace Sheet

variable (S : Sheet)

lemma intrinsic (ω : Angle) (s : ℝ) :
    S.complete.price ω s =
      S.kinetic (s,sky ω) + Screen.det (sky ω) (S.C (s,sky ω)) * S.e (s,sky ω) := by
  rw [S.price_eq,S.area_formula,S.kinetic_eq]
  rfl

lemma dominated : ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
    ∀ ω, ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi (0:ℝ)), ‖S.complete.price ω s‖ ≤ b s := by
  obtain ⟨m,hm,hM⟩ := S.matter
  obtain ⟨k,hk,hK⟩ := S.kinetic_bound
  refine ⟨k+m,hk.add hm,fun ω => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_off_finite (S.finite (sky ω))]
    with s hs hn
  have ho : S.off (s,sky ω) := ⟨hs,hn⟩
  have hp : 0 ≤ S.complete.price ω s :=
    add_nonneg (div_nonneg (sq_nonnegative _) ((S.X ω).ρ_pos hs.le).le)
      (mul_nonneg ((S.X ω).ρ_pos hs.le).le (S.cone ω s ho).1)
  rw [Real.norm_eq_abs,abs_of_nonneg hp,S.intrinsic,S.area_formula]
  exact add_le_add (hK s hs ω) (hM s hs ω ho)

def openRay (ω : Angle) := {s : ℝ | S.off (s,sky ω)}

lemma openRay_open (ω : Angle) : IsOpen (S.openRay ω) :=
  S.off_open.preimage (continuous_id'.prodMk continuous_const)

lemma off_ae (ω : Angle) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi (0:ℝ)), S.off (s,sky ω) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_off_finite (S.finite (sky ω))]
    with s hs hn using ⟨hs,hn⟩


lemma continuous_price {z : Param} (ho : S.off (point z)) :
    ContinuousAt (fun p : Param => S.complete.price p.1 p.2) z := by
  simp_rw [S.intrinsic]
  have ht := S.kinetic_cont (point z) ⟨ho.1.le,point_mem z⟩
  have hp : Tendsto point (𝓝 z) (𝓝[Ici 0 ×ˢ S2] (point z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨point_c.tendsto _,?_⟩
    have hv : ∀ᶠ y in 𝓝 (point z), S.off y := S.off_open.mem_nhds ho
    filter_upwards [(point_c.tendsto z).eventually hv] with y hy
    exact ⟨hy.1.le,point_mem y⟩
  have hk : ContinuousAt (S.kinetic ∘ point) z := ht.tendsto.comp hp
  have hd := det_continuous.comp (continuous_snd.prodMk S.C_smooth.continuous)
  have he := (S.regular _ (point_mem z) ho).2.2.1.continuousAt
  exact hk.add (((hd.comp point_c).continuousAt).mul (he.comp point_c.continuousAt))

lemma cost_measurable (ω : Angle) :
    AEStronglyMeasurable (S.complete.price ω) (MeasureTheory.volume.restrict (Ioi (0:ℝ))) := by
  have ha : ∀ᵐ s ∂(MeasureTheory.volume : Measure ℝ), s ∉ S.cuts (sky ω) :=
    ae_iff.mpr (by simp only [not_not]; exact (S.finite (sky ω)).measure_zero MeasureTheory.volume)
  have he : Ioi (0:ℝ) =ᵐ[MeasureTheory.volume] S.openRay ω := by
    filter_upwards [ha] with t ht
    exact ⟨fun h => ⟨h,ht⟩,fun h => h.1⟩
  rw [Measure.restrict_congr_set he]
  apply ContinuousOn.aestronglyMeasurable _ (S.openRay_open ω).measurableSet
  intro s hs
  exact ((S.continuous_price (z := (ω,s)) hs).comp
    (f := fun t => (ω,t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt


lemma cost_cont : Continuous S.complete.cost := by
  obtain ⟨b,hb,h⟩ := S.dominated
  apply continuous_iff_continuousAt.mpr
  intro ω
  refine continuousAt_of_dominated (F := S.complete.price) (Eventually.of_forall S.cost_measurable)
    (Eventually.of_forall h) hb ?_
  filter_upwards [S.off_ae ω] with t ht
  exact (S.continuous_price (z := (ω,t)) ht).comp (f := fun p => (p,t))
    (continuousAt_id.prodMk continuousAt_const)

theorem laws : S.complete.Laws where
  hp := S.pressure
  continuous := S.flux_cont
  momentum ω s hs hn := S.momentum ω s (S.avoids hs hn)
  decay := S.w_decay
  cone ω s hs hn := S.cone ω s (S.avoids hs hn)
  radial ω := by
    obtain ⟨b,hb,h⟩ := S.dominated
    exact Integrable.mono' hb (S.cost_measurable ω) (h ω)
  angular := integrable_skyProb S.cost_cont.continuousOn

end Sheet

end Atom

end RN


end

end NullPenrose.ShearedFit
