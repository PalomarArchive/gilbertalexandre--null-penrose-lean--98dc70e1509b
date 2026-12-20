module

public import NullPenrose.Restart.Price
public import NullPenrose.ShearedComplete.RNCharge

/-!
# Transport of the Coulomb energy through an exact restart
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

namespace Current

/-- The exterior cost of a Coulomb field with transported squared electric
and magnetic fluxes. H is a continuous extension of their sum on the sky. -/
structure Coulomb (A : Current) (S : Physical) (H : V3 → ℝ) : Prop where
  continuous : Continuous H
  nonneg : ∀ ω, 0 ≤ H (sky ω)
  outside : ∀ ω s, (S.X ω).T ≤ s →
    A.outside (s,sky ω) = H (sky ω) / (s + (S.X ω).u)^4

variable (S : Physical) (H : V3 → ℝ) (ω : Angle)

def exterior (s : ℝ) : ℝ :=
  if s < (S.X ω).T then 0 else H (sky ω) / (s + (S.X ω).u)^2

theorem exterior_indicator :
    exterior S H ω = (Ici (S.X ω).T).indicator (fun s => H (sky ω) / (s + (S.X ω).u)^2) := by
  funext s
  rcases lt_or_ge s (S.X ω).T with h | h
  · simp [exterior,h,h.not_ge]
  · simp [exterior,h,h.not_gt]

theorem exterior_integral :
    IntegrableOn (exterior S H ω) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), exterior S H ω s) = H (sky ω) / ((S.X ω).T + (S.X ω).u) := by
  let T := (S.X ω).T
  let u := (S.X ω).u
  have hi := integral_Ioi_shift_inv_pow 0 (S.X ω).hTu
  have h := (hi.1.const_mul (H (sky ω)))
  have hc : Ioi (0:ℝ) ∩ Ici T = Ici T :=
    inter_eq_right.mpr (fun _ hs => (S.X ω).hT.trans_le hs)
  have hfun : (fun s => H (sky ω) / (s + u)^2) = fun s => H (sky ω) * (1 / (s + u)^(0+2)) := by
    funext s
    ring
  rw [exterior_indicator, hfun]
  refine ⟨?_,?_⟩
  · rw [integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet,inter_comm,hc,
      integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)]
    exact h
  · rw [setIntegral_indicator measurableSet_Ici,hc,integral_Ici_eq_integral_Ioi,integral_const_mul]
    change H (sky ω) * (∫ s in Ioi (S.X ω).T, 1 / (s + (S.X ω).u)^(0+2)) = _
    rw [hi.2]
    simp [div_eq_mul_inv]

theorem u_cont : Continuous fun θ => (S.X θ).u :=
  (S.delay.continuous.comp continuous_nVec).congr fun θ => (S.radius θ).symm

theorem T_cont : Continuous fun θ => (S.X θ).T :=
  (S.time.continuous.comp continuous_nVec).congr fun θ => (S.graph θ).symm

variable {S H} {A : Current}

namespace Coulomb

variable (h : A.Coulomb S H)
include h

theorem exterior_nonneg (ω : Angle) (s : ℝ) : 0 ≤ exterior S H ω s := by
  unfold exterior
  split
  · exact le_rfl
  · exact div_nonneg (h.nonneg ω) (sq_nonneg _)

theorem exterior_continuous :
    Continuous fun θ => ∫ s in Ioi (0:ℝ), exterior S H θ s := by
  simp_rw [(exterior_integral S H _).2]
  exact (h.continuous.comp continuous_nVec).div ((T_cont S).add (u_cont S))
    fun θ => (S.X θ).hTu.ne'

theorem exterior_measurable : Measurable (exterior S H).uncurry := by
  have ht : MeasurableSet {p : Angle × ℝ | p.2 < (S.X p.1).T} :=
    measurableSet_lt measurable_snd ((T_cont S).comp continuous_fst).measurable
  exact Measurable.ite ht measurable_const
    (((h.continuous.comp continuous_nVec).comp continuous_fst).measurable.div
      (((continuous_snd.add ((u_cont S).comp continuous_fst)).pow 2).measurable))

theorem exterior_level {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun θ => exterior S H θ s) skyProb := by
  have hm : MeasurableSet {θ : Angle | s < (S.X θ).T} := measurableSet_lt measurable_const
    (T_cont S).measurable
  have hc : Continuous (fun θ => H (sky θ) / (s + (S.X θ).u)^2) := by
    apply (h.continuous.comp continuous_nVec).div ((continuous_const.add (u_cont S)).pow 2)
    intro θ
    exact pow_ne_zero _ (add_pos_of_nonneg_of_pos hs
      (((S.X θ).r_pos le_rfl).trans_le (radius_le_intercept _))).ne'
  exact integrable_split (p := fun θ => s < (S.X θ).T) hm (integrable_const _)
    (integrable_skyProb hc.continuousOn)

theorem exterior_prod :
    Integrable (exterior S H).uncurry (skyProb.prod (MeasureTheory.volume.restrict (Ioi 0))) := by
  apply (integrable_prod_iff h.exterior_measurable.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun θ => (exterior_integral S H θ).1,?_⟩
  refine (integrable_skyProb h.exterior_continuous.continuousOn).congr ?_
  filter_upwards with θ
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ =>
    (Real.norm_of_nonneg (h.exterior_nonneg θ t)).symm

theorem price_split (ω : Angle) (s : ℝ) :
    A.price S 0 ω s = emptyPrice S 0 ω s + exterior S H ω s := by
  simp only [price, emptyPrice, exterior, e, volume, zero_add]
  rcases lt_or_ge s (S.X ω).T with ht | ht
  · simp [ht]
  · have h₀ : 0 < s + (S.X ω).u :=
      lt_of_lt_of_le (S.X ω).hTu (add_le_add_left ht _)
    rw [ite_eq_right ht.not_gt, ite_eq_right ht.not_gt, ite_eq_right ht.not_gt,
      h.outside ω s ht, (S.X ω).r_tail ht]
    field_simp
    ring

theorem price_zero (ω : Angle) : IntegrableOn (A.price S 0 ω) (Ioi 0) := by
  refine ((emptyPrice_zero S ω).add (exterior_integral S H ω).1).congr ?_
  exact Eventually.of_forall fun s => (h.price_split ω s).symm

theorem level_cost {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω => A.price S 0 ω s) skyProb := by
  refine ((emptyPrice_level_integrable S hs).add (h.exterior_level hs)).congr ?_
  exact Eventually.of_forall fun θ => (h.price_split θ s).symm

theorem price_prod (τ : ℝ) (hτ : 0 ≤ τ) :
    Integrable (A.price S 0).uncurry (skyProb.prod (MeasureTheory.volume.restrict (Ioi τ))) := by
  refine ((emptyPrice_prod S τ hτ).add (h.exterior_prod.mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioi_subset_Ioi hτ) le_rfl)))).congr ?_
  exact Eventually.of_forall fun p => (h.price_split p.1 p.2).symm

/-- The appended tail contributes the squared transported flux divided by
the graph radius. -/
theorem price_eq (ω : Angle) :
    (∫ s in Ioi (0:ℝ), A.price S 0 ω s) =
      S.flatPrice ω + H (sky ω) / ((S.X ω).T + (S.X ω).u) := by
  simp_rw [h.price_split]
  rw [integral_add (emptyPrice_zero S ω) (exterior_integral S H ω).1,emptyPrice_eq,
    (exterior_integral S H ω).2]

end Coulomb

theorem price_translate (A : Current) (S : Physical) (τ : ℝ) (ω : Angle) (s : ℝ) :
    A.price S τ ω s = A.price S 0 ω (τ+s) := by
  simp only [price,e,kinetic,volume,zero_add,w_translate S ω τ]

theorem price_restart (A : Current) (S : Physical) (τ : ℝ) (ω : Angle) :
    (∫ s in Ioi (0:ℝ), A.price S τ ω s) = ∫ s in Ioi τ, A.price S 0 ω s := by
  have h := (radialShift τ).integral_comp (MeasurableEquiv.addLeft τ).measurableEmbedding
    (A.price S 0 ω)
  simpa only [A.price_translate S τ ω] using h

namespace Coulomb

variable (h : A.Coulomb S H)
include h

theorem cost (τ : ℝ) (hτ : 0 ≤ τ) (ω : Angle) :
    IntegrableOn (A.price S τ ω) (Ioi 0) := by
  refine ((radialShift τ).integrable_comp_of_integrable
    ((h.price_zero ω).mono_set (Ioi_subset_Ioi hτ))).congr ?_
  exact Eventually.of_forall fun s => (A.price_translate S τ ω s).symm

theorem angular (τ : ℝ) (hτ : 0 ≤ τ) :
    Integrable (fun θ => ∫ s in Ioi (0:ℝ), A.price S τ θ s) skyProb := by
  simpa only [A.price_restart S τ, Function.uncurry] using (h.price_prod τ hτ).integral_prod_left

theorem price_level :
    IntegrableOn (fun s => ∫ θ, A.price S 0 θ s ∂skyProb) (Ioi 0) :=
  (h.price_prod 0 le_rfl).integral_prod_right

theorem price_swap (τ : ℝ) (hτ : 0 ≤ τ) :
    (∫ θ, (∫ s in Ioi (0:ℝ), A.price S τ θ s) ∂skyProb) =
      ∫ s in Ioi τ, ∫ θ, A.price S 0 θ s ∂skyProb := by
  simp_rw [A.price_restart S τ]
  exact integral_integral_swap (h.price_prod τ hτ)

end Coulomb

end Current

end RN


end

end NullPenrose.ShearedFit
