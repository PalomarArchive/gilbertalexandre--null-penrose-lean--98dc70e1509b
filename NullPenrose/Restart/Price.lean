module

public import NullPenrose.Restart.Motion

/-!
# The exact physical energy of a translated characteristic ray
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

variable (S : Physical) (ω : Angle) {s : ℝ}

theorem emptyPrice_inner (hs : s < (S.X ω).T) : emptyPrice S 0 ω s = S.cost ω s := by
  simp only [emptyPrice, kinetic, volume, w, zero_add, ite_eq_left hs, Physical.cost, sky]

theorem emptyPrice_outer (hs : (S.X ω).T ≤ s) :
    emptyPrice S 0 ω s = components S.tail ω s 0 ^ 2 + components S.tail ω s 1 ^ 2 := by
  have h := kinetic_tail ((basisCoframe S).ray ω) (components S.tail ω) hs
  dsimp only [Momentum.kinetic] at h
  rw [axes_frame_eq, S.determinant axesTrial ω ((S.X ω).hT.le.trans hs)] at h
  simpa only [emptyPrice, kinetic, volume, w, zero_add, ite_eq_right hs.not_gt, mul_zero,
    add_zero] using h

theorem emptyPrice_eq_flat (hs : 0 ≤ s) (ht : s ≠ (S.X ω).T) :
    let G := basisCoframe S
    emptyPrice S 0 ω s = flat (G.ray ω) (S.fields.w G ω) (S.fields.energy ω) s := by
  dsimp only
  rcases lt_or_gt_of_ne ht with h | h
  · rw [emptyPrice_inner S ω h]
    exact (S.cost_eq axesTrial ω ⟨hs,h.le⟩).symm
  · rw [emptyPrice_outer S ω h.le, flat_tail _ _ _ h.le, S.energy_outer ω h,
      axes_w S ω ht]
    simp [w,h.not_gt]

theorem emptyPrice_ae :
    let G := basisCoframe S
    emptyPrice S 0 ω =ᵐ[MeasureTheory.volume.restrict (Ioi 0)]
      flat (G.ray ω) (S.fields.w G ω) (S.fields.energy ω) := by
  filter_upwards [ae_restrict_mem (μ := MeasureTheory.volume) (measurableSet_Ioi (a := (0:ℝ))),
    ae_restrict_of_ae (Measure.ae_ne MeasureTheory.volume (S.X ω).T)] with t hs ht
  exact emptyPrice_eq_flat S ω (le_of_lt hs) ht

theorem emptyPrice_zero : IntegrableOn (emptyPrice S 0 ω) (Ioi 0) :=
  ((S.admissible axesTrial).flat_integrable ω).congr (emptyPrice_ae S ω).symm

theorem emptyPrice_eq : (∫ s in Ioi (0:ℝ), emptyPrice S 0 ω s) = S.flatPrice ω :=
  (integral_congr_ae (emptyPrice_ae S ω)).trans (S.price_eq axesTrial ω)

theorem emptyPrice_nonneg (hs : 0 ≤ s) : 0 ≤ emptyPrice S 0 ω s := by
  have hk : 0 ≤ kinetic S 0 ω s := by unfold kinetic volume; positivity
  refine add_nonneg hk (mul_nonneg (sq_nonneg _) ?_)
  rw [zero_add]
  split
  · exact (S.cone ω s ⟨hs,le_of_lt (by assumption)⟩).1
  · exact le_rfl

theorem radialShift (τ : ℝ) :
    MeasurePreserving (fun s => τ+s) (MeasureTheory.volume.restrict (Ioi 0))
      (MeasureTheory.volume.restrict (Ioi τ)) := by
  simpa only [show (fun s => τ+s) ⁻¹' Ioi τ = Ioi 0 by ext; simp] using
    (measurePreserving_add_left MeasureTheory.volume τ).restrict_preimage (measurableSet_Ioi (a := τ))

theorem emptyPrice_translate (S : Physical) (τ : ℝ) (ω : Angle) (s : ℝ) :
    emptyPrice S τ ω s = emptyPrice S 0 ω (τ+s) := by
  simp only [emptyPrice,kinetic,volume,zero_add,w_translate S ω τ]

theorem emptyPrice_integrable (S : Physical) (τ : ℝ) (hτ : 0 ≤ τ) (ω : Angle) :
    IntegrableOn (emptyPrice S τ ω) (Ioi 0) := by
  refine ((radialShift τ).integrable_comp_of_integrable
    ((emptyPrice_zero S ω).mono_set (Ioi_subset_Ioi hτ))).congr ?_
  exact Eventually.of_forall fun s => (emptyPrice_translate S τ ω s).symm

theorem emptyPrice_restart (S : Physical) (τ : ℝ) (ω : Angle) :
    (∫ s in Ioi (0:ℝ), emptyPrice S τ ω s) = ∫ s in Ioi τ, emptyPrice S 0 ω s := by
  have h := (radialShift τ).integral_comp (MeasurableEquiv.addLeft τ).measurableEmbedding
    (emptyPrice S 0 ω)
  simpa only [emptyPrice_translate S τ ω] using h

/-- Continuous one-sided extensions are used only to establish measurability.
The connection and matter price can have a nonzero jump. -/
def innerPrice (s : ℝ) (ω : Angle) :=
  let G := basisCoframe S
  S.fields.compactEnergy G s ω + Dt (G.ray ω) (max s 0) * S.e s (sky ω)

def outerPrice (s : ℝ) (ω : Angle) :=
  components S.tail ω s 0 ^ 2 + components S.tail ω s 1 ^ 2

theorem innerPrice_continuous : Continuous (innerPrice S).uncurry :=
  (S.admissible axesTrial).compact_cont.add
    ((basisCoframe S).Dt_continuous.mul
      (S.he.comp (continuous_fst.prodMk (continuous_nVec.comp continuous_snd))))

theorem outerPrice_continuous : Continuous (outerPrice S).uncurry := by
  have ht : Continuous (fun p : ℝ × Angle => S.tail p.1 (sky p.2)) :=
    S.tail_cont.comp (continuous_fst.prodMk (continuous_nVec.comp continuous_snd))
  exact ((ht.dotProduct (continuous_eθ.comp continuous_snd)).pow 2).add
    ((ht.dotProduct (continuous_eφ.comp continuous_snd)).pow 2)

theorem innerPrice_eq (hs : s ∈ Icc 0 (S.X ω).T) :
    innerPrice S s ω = S.cost ω s := by
  let G := basisCoframe S
  have h := S.fields.kinetic_eq G ω hs
  dsimp only [Momentum.kinetic] at h
  dsimp only [innerPrice]
  rw [max_eq_left hs.1, ← h, S.determinant axesTrial ω hs.1]
  change _ / (S.X ω).r s ^ 2 + _ = _
  rw [S.inner_weight axesTrial ω hs.2, Turn.vec_norm]
  rfl

theorem emptyPrice_cases (hs : 0 ≤ s) :
    emptyPrice S 0 ω s = if s < (S.X ω).T then innerPrice S s ω else outerPrice S s ω := by
  split
  · rename_i h
    exact (emptyPrice_inner S ω h).trans (innerPrice_eq S ω ⟨hs,h.le⟩).symm
  · rename_i h
    exact emptyPrice_outer S ω (le_of_not_gt h)

/-- Joint measurability of the exact joined price. -/
theorem emptyPrice_measurable :
    Measurable (fun p : Angle × ℝ => emptyPrice S 0 p.1 (max p.2 0)) := by
  have hc : Continuous (fun p : Angle × ℝ => (max p.2 0,p.1)) :=
    (continuous_snd.max continuous_const).prodMk continuous_fst
  simp_rw [emptyPrice_cases S _ (le_max_right _ _)]
  exact Measurable.ite (measurableSet_lt hc.fst.measurable
    ((basisCoframe S).T_continuous.comp continuous_fst).measurable)
      ((innerPrice_continuous S).comp hc).measurable ((outerPrice_continuous S).comp hc).measurable

theorem integrable_split {f g : Angle → ℝ} {p : Angle → Prop} [DecidablePred p]
    (hp : MeasurableSet {θ | p θ}) (hf : Integrable f skyProb) (hg : Integrable g skyProb) :
    Integrable (fun θ => if p θ then f θ else g θ) skyProb := by
  classical
  refine (Integrable.piecewise hp.nullMeasurableSet hf.integrableOn hg.integrableOn).congr ?_
  filter_upwards with θ
  simp [Set.piecewise]

private theorem integral_two_pieces {f g : ℝ → Angle → ℝ} {T : Angle → ℝ} {J : Angle → ℝ}
    (ht : Continuous T) (hf : Continuous f.uncurry) (hg : Continuous g.uncurry)
    (he : ∀ θ, J θ = if s < T θ then f s θ else g s θ) : Integrable J skyProb := by
  have hm : MeasurableSet {θ : Angle | s < T θ} := measurableSet_lt measurable_const ht.measurable
  have hi : Continuous (f s) := hf.comp ((continuous_const (y := s)).prodMk continuous_id)
  have ho : Continuous (g s) := hg.comp ((continuous_const (y := s)).prodMk continuous_id)
  refine (integrable_split (f := f s) (g := g s)
    (p := fun θ => s < T θ) hm (integrable_skyProb hi.continuousOn)
      (integrable_skyProb ho.continuousOn)).congr ?_
  exact Eventually.of_forall fun θ => (he θ).symm

theorem emptyPrice_level_integrable (hs : 0 ≤ s) :
    Integrable (fun θ => emptyPrice S 0 θ s) skyProb := by
  have ht : Continuous (fun θ => (S.X θ).T) :=
    (S.time.continuous.comp continuous_nVec).congr fun θ => (S.graph θ).symm
  exact integral_two_pieces (s := s) ht (innerPrice_continuous S) (outerPrice_continuous S)
    (fun θ => emptyPrice_cases S θ hs)

/-- Product-space integrability before discarding the initial interval.
This follows from the physical flat price and its nonnegative density. -/
theorem emptyPrice_prod_zero :
    Integrable (emptyPrice S 0).uncurry (skyProb.prod (MeasureTheory.volume.restrict (Ioi 0))) := by
  have hm : AEStronglyMeasurable (emptyPrice S 0).uncurry
      (skyProb.prod (MeasureTheory.volume.restrict (Ioi 0))) := by
    refine (emptyPrice_measurable S).aestronglyMeasurable.congr ?_
    have hs : ∀ᵐ p ∂skyProb.prod (MeasureTheory.volume.restrict (Ioi (0:ℝ))), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hs] with p hp
    simp [max_eq_left hp.le,Function.uncurry]
  apply (integrable_prod_iff hm).mpr
  refine ⟨Eventually.of_forall (emptyPrice_zero S),?_⟩
  refine (S.admissible axesTrial).flat_integral_integrable.congr ?_
  filter_upwards with θ
  refine (integral_congr_ae (emptyPrice_ae S θ).symm).trans ?_
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
    (Real.norm_of_nonneg (emptyPrice_nonneg S θ (le_of_lt ht))).symm

theorem emptyPrice_prod (τ : ℝ) (hτ : 0 ≤ τ) :
    Integrable (emptyPrice S 0).uncurry (skyProb.prod (MeasureTheory.volume.restrict (Ioi τ))) :=
  (emptyPrice_prod_zero S).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioi_subset_Ioi hτ) le_rfl))

theorem emptyPrice_sky (τ : ℝ) (hτ : 0 ≤ τ) :
    Integrable (fun θ => ∫ s in Ioi (0:ℝ), emptyPrice S τ θ s) skyProb := by
  simpa only [emptyPrice_restart S τ, Function.uncurry] using (emptyPrice_prod S τ hτ).integral_prod_left

theorem emptyPrice_level :
    IntegrableOn (fun s => ∫ θ, emptyPrice S 0 θ s ∂skyProb) (Ioi 0) :=
  (emptyPrice_prod_zero S).integral_prod_right

theorem emptyPrice_swap (τ : ℝ) (hτ : 0 ≤ τ) :
    (∫ θ, (∫ s in Ioi (0:ℝ), emptyPrice S τ θ s) ∂skyProb) =
      ∫ s in Ioi τ, ∫ θ, emptyPrice S 0 θ s ∂skyProb := by
  simp_rw [emptyPrice_restart S τ]
  exact integral_integral_swap (emptyPrice_prod S τ hτ)

end RN


end

end NullPenrose.ShearedFit
