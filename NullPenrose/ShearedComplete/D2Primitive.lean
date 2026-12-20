module

public import NullPenrose.ShearedComplete.D2Data

/-!
# Integrating a density with a moving jump and an integrable tail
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


namespace D2


lemma continuous_integral {F : Angle → ℝ → ℝ} (hf : Continuous F.uncurry)
    {R : ℝ} (hr : 0 ≤ R) {b : ℝ → ℝ} (hb : IntegrableOn b (Ioi R))
    (h : ∀ s ∈ Ioi R, ∀ ω, ‖F ω s‖ ≤ b s) :
    (∀ ω, IntegrableOn (F ω) (Ioi 0)) ∧
    Continuous (fun ω => ∫ s in Ioi (0:ℝ), F ω s) := by
  have hc (ω) : Continuous (F ω) := hf.comp (continuous_const.prodMk continuous_id)
  have ht (ω) : IntegrableOn (F ω) (Ioi R) :=
    Integrable.mono' hb (hc ω).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => h s hs ω))
  have hi (ω) : IntegrableOn (F ω) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hr,integrableOn_union]
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
      ((hc ω).intervalIntegrable _ _),ht ω⟩
  refine ⟨hi,?_⟩
  simp_rw [← intervalIntegral.integral_interval_add_Ioi (hi _) (ht _)]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf
    continuous_const).add ?_
  apply continuous_iff_continuousAt.mpr
  intro ω
  exact continuousAt_of_dominated (F := F)
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    (Eventually.of_forall fun t =>
      (ae_restrict_mem measurableSet_Ioi).mono (fun s hs => h s hs t)) hb
    (Eventually.of_forall fun s =>
      (hf.comp (continuous_id.prodMk continuous_const)).continuousAt)


lemma continuous_jump {F G f : Angle → ℝ → ℝ}
    (hf : Continuous F.uncurry) (hg : Continuous G.uncurry)
    {T : Angle → ℝ} (ht : Continuous T) (hp : ∀ ω, 0 ≤ T ω)
    (left : ∀ ω, EqOn (f ω) (F ω) (Ioc 0 (T ω)))
    (right : ∀ ω, EqOn (f ω) (G ω) (Ioi (T ω)))
    {R : ℝ} (hr : 0 ≤ R) (hT : ∀ ω, T ω < R) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ioi R)) (h : ∀ s ∈ Ioi R, ∀ ω, ‖f ω s‖ ≤ b s) :
    (∀ ω, IntegrableOn (f ω) (Ioi 0)) ∧
    Continuous (fun ω => ∫ s in Ioi (0:ℝ), f ω s) := by
  obtain ⟨hig,hcg⟩ := continuous_integral hg hr hb fun s hs ω => by
    rw [← right ω ((hT ω).trans hs)]
    exact h s hs ω
  have hi (ω) : IntegrableOn (f ω) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (hp ω),integrableOn_union]
    have hc : Continuous (F ω) := hf.comp (continuous_const.prodMk continuous_id)
    exact ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le (hp ω)).mp
      (hc.intervalIntegrable _ _)).congr_fun (left ω).symm measurableSet_Ioc,
      ((hig ω).mono_set (Ioi_subset_Ioi (hp ω))).congr_fun (right ω).symm measurableSet_Ioi⟩
  refine ⟨hi,?_⟩
  have he (ω) : (∫ s in Ioi (0:ℝ), f ω s) = (∫ s in 0..T ω, F ω s) -
      (∫ s in 0..T ω, G ω s) + ∫ s in Ioi (0:ℝ), G ω s := by
    rw [← intervalIntegral.integral_interval_add_Ioi (hi ω)
      ((hi ω).mono_set (Ioi_subset_Ioi (hp ω))),
      ← intervalIntegral.integral_interval_add_Ioi (hig ω)
        ((hig ω).mono_set (Ioi_subset_Ioi (hp ω))),
      intervalIntegral.integral_of_le (hp ω),intervalIntegral.integral_of_le (hp ω),
      setIntegral_congr_fun measurableSet_Ioc (left ω),
      setIntegral_congr_fun measurableSet_Ioi (right ω)]
    ring
  simp_rw [he]
  exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf ht).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg ht)).add hcg

end D2

end RN


end

end NullPenrose.ShearedFit
