module

public import NullPenrose.ShearedComplete.MaxwellGauss

/-!
# Charge of each level, including level sets of positive angular measure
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

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

def gate (τ : ℝ) (n : ℕ) (s : ℝ) := max (1 - n * max (s-τ) 0) 0

variable {τ : ℝ} {n : ℕ} {s : ℝ} {T : V3 → ℝ} {f : ℝ → V3 → ℝ} {F : ℝ → V3 → V3}

theorem gate_bound (τ : ℝ) (n : ℕ) (s a : ℝ) : ‖gate τ n s * a‖ ≤ ‖a‖ := by
  have h : gate τ n s ≤ 1 := max_le (sub_le_self _ (by positivity)) zero_le_one
  rw [norm_mul, Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ gate τ n s from le_max_right _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem gate_limit (τ s a : ℝ) : Tendsto (fun n => gate τ n s * a) atTop
    (𝓝 (if s ≤ τ then a else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : s ≤ τ
  · exact Eventually.of_forall fun n => by simp [gate,h]
  · have hs := sub_pos.mpr (not_le.mp h)
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / (s-τ))
    filter_upwards [eventually_ge_atTop N] with n hn
    have ha := (div_lt_iff₀ hs).mp (hN.trans_le (Nat.cast_le.mpr hn))
    simp only [gate,ite_eq_right h,max_eq_left hs.le,max_eq_right (sub_nonpos.mpr ha.le),zero_mul]

theorem gate_integral (τ b : ℝ) (hτ : 0 ≤ τ) (hb : 0 ≤ b) {D : ℝ → ℝ} (h : Continuous D) :
    Tendsto (fun n => ∫ s in (0:ℝ)..b, gate τ n s * D s) atTop
      (𝓝 (∫ s in (0:ℝ)..min b τ, D s)) := by
  simp only [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le (le_min hb hτ)]
  rw [← show Ioc (0:ℝ) b ∩ Iic τ = Ioc 0 (min b τ) from Ioc_inter_Iic _ _ _,
    ← setIntegral_indicator measurableSet_Iic]
  refine tendsto_integral_of_dominated_convergence (fun s => ‖D s‖) (fun n => ?_)
    (h.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun n => Eventually.of_forall fun s => gate_bound τ n s _) (Eventually.of_forall fun s => ?_)
  · exact ((show Continuous (gate τ n) by unfold gate; fun_prop).mul h).aestronglyMeasurable
  · simpa only [Set.indicator,mem_Iic] using gate_limit τ s (D s)

def closedLevel (T : V3 → ℝ) (f : ℝ → V3 → ℝ) (F : ℝ → V3 → V3) (τ : ℝ) (ω : Angle) :=
  if τ < T (sky ω) then f τ (sky ω) else onGraph T f F ω

def gated (F : ℝ → V3 → V3) (τ : ℝ) (n : ℕ) (s : ℝ) := gate τ n s • F s

namespace Flux

variable (h : Flux T f F)
include h

theorem gated_reg (τ : ℝ) (n : ℕ) : Regular univ (gated F τ n) := by
  have hg := (show Continuous (gate τ n) by unfold gate; fun_prop).comp
    (continuous_snd : Continuous (@Prod.snd V3 ℝ))
  refine ⟨hg.continuousOn.smul h.reg.continuous, fun s x _ =>
    (h.reg.diff s x trivial).const_smul _, (hg.continuousOn.smul h.reg.derivative).congr ?_⟩
  intro p _
  exact fderiv_const_smul (h.reg.diff _ _ trivial) _

theorem gated_eq (τ : ℝ) (n : ℕ) (ω : Angle) :
    boundary T (gated F τ n) ω =
      (∫ s in (0:ℝ)..T (sky ω), gate τ n s * divZS F s ω) +
      gate τ n (T (sky ω)) * graphTerm T F ω := by
  have hd (s : ℝ) : divZS (gated F τ n) s ω = gate τ n s * divZS F s ω := by
    simp only [divZS,divD,gated,fderiv_const_smul (h.reg.diff _ _ trivial),
      smul_apply,smul_dotProduct,smul_eq_mul]
    ring
  have hs (s : ℝ) (x : V3) : gated F τ n s x = gate τ n s • F s x := rfl
  simp only [boundary,hd,graphTerm,hs,smul_dotProduct,smul_eq_mul,sky]
  ring

theorem gated_stokes (τ : ℝ) (n : ℕ) :
    Integrable (boundary T (gated F τ n)) skyProb ∧
    (∫ ω, boundary T (gated F τ n) ω ∂skyProb) = 0 := by
  refine stokes_graph (fun _ _ => univ_mem) (h.gated_reg τ n) h.time
    (fun θ φ => h.nonneg (θ,φ)) ?_
  intro s hs θ φ ht
  change (gate τ n s • F s (nVec θ φ)) ⬝ᵥ nVec θ φ = 0
  rw [smul_dotProduct,show F s (nVec θ φ) ⬝ᵥ nVec θ φ = 0 from
    h.tangent s hs (θ,φ) ht,smul_zero]

theorem gated_tendsto (hτ : 0 ≤ τ) (ω : Angle) :
    Tendsto (fun n => boundary T (gated F τ n) ω) atTop
      (𝓝 (closedLevel T f F τ ω - f 0 (sky ω))) := by
  have hd := div_continuous h.reg ω trivial
  have ht := h.nonneg ω
  have hg := (gate_integral τ _ hτ ht hd).add (gate_limit τ (T (sky ω)) (graphTerm T F ω))
  have he : (∫ s in (0:ℝ)..min (T (sky ω)) τ, divZS F s ω) =
      f (min (T (sky ω)) τ) (sky ω) - f 0 (sky ω) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_min ht hτ) (h.slice ω).continuousOn
      (fun s hs => h.eqn ω s hs.1 (hs.2.trans_le (min_le_left _ _))) (hd.intervalIntegrable _ _)
  simp only [h.gated_eq,closedLevel,onGraph]
  rw [he] at hg
  rcases lt_or_ge τ (T (sky ω)) with hlt|hle
  · simpa [hlt,not_le.mpr hlt,min_eq_right hlt.le] using hg
  · rw [ite_eq_right (not_lt.mpr hle)]
    rw [ite_eq_left hle,min_eq_left hle] at hg
    convert hg using 2
    ring

theorem continuous_graphTerm : Continuous (graphTerm T F) := by
  have ht := (h.time.continuous_fderiv one_ne_zero).comp continuous_nVec
  have hf := h.reg.continuous.comp_continuous
    (continuous_nVec.prodMk (h.time.continuous.comp continuous_nVec)) (fun _ => ⟨trivial,trivial⟩)
  exact ((ht.clm_apply continuous_eθ).mul (hf.dotProduct continuous_eθ)).add
    ((ht.clm_apply continuous_eφ).mul (hf.dotProduct continuous_eφ))

theorem continuous_div : Continuous (uncurry fun ω s => divZS F s ω) := by
  have hd := h.reg.derivative.comp_continuous
    ((continuous_nVec.comp continuous_fst).prodMk (continuous_snd : Continuous (@Prod.snd Angle ℝ)))
    (fun _ => ⟨trivial,trivial⟩)
  have ht := continuous_eθ.comp (continuous_fst : Continuous (@Prod.fst Angle ℝ))
  have hp := continuous_eφ.comp (continuous_fst : Continuous (@Prod.fst Angle ℝ))
  exact ((hd.clm_apply ht).dotProduct ht).add ((hd.clm_apply hp).dotProduct hp)

theorem continuous_graph : Continuous (onGraph T f F) :=
  (h.cont.comp ((h.time.continuous.comp continuous_nVec).prodMk continuous_nVec)).add
    h.continuous_graphTerm

theorem integrable_level (τ : ℝ) : Integrable (closedLevel T f F τ) skyProb := by
  have hi : Continuous fun ω : Angle => f τ (sky ω) :=
    h.cont.comp (continuous_const.prodMk continuous_nVec)
  have hs : MeasurableSet {ω : Angle | τ < T (sky ω)} :=
    measurableSet_lt measurable_const (h.time.continuous.comp continuous_nVec).measurable
  exact Integrable.piecewise hs.nullMeasurableSet
    (integrable_skyProb hi.continuousOn).integrableOn
    (integrable_skyProb h.continuous_graph.continuousOn).integrableOn

theorem gated_bound (τ : ℝ) (n : ℕ) (ω : Angle) :
    ‖boundary T (gated F τ n) ω‖ ≤
      (∫ s in (0:ℝ)..T (sky ω), ‖divZS F s ω‖) + ‖graphTerm T F ω‖ := by
  rw [h.gated_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (gate_bound _ _ _ _))
  have hd := div_continuous h.reg ω trivial
  have hg : Continuous (gate τ n) := by unfold gate; fun_prop
  exact (intervalIntegral.norm_integral_le_integral_norm (h.nonneg ω)).trans
    (intervalIntegral.integral_mono_on (h.nonneg ω)
      ((hg.mul hd).norm.intervalIntegrable _ _) (hd.norm.intervalIntegrable _ _)
      (fun _ _ => gate_bound _ _ _ _))

/-- The outgoing side includes the entire level set of the cut time, even
when it has positive measure. The incoming differential equation is needed
only strictly below the graph. -/
theorem level (hτ : 0 ≤ τ) :
    (∫ ω, closedLevel T f F τ ω ∂skyProb) = ∫ ω, f 0 (sky ω) ∂skyProb := by
  have hd : Continuous (fun ω : Angle => ∫ s in (0:ℝ)..T (sky ω), ‖divZS F s ω‖) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun ω s => ‖divZS F s ω‖) h.continuous_div.norm (h.time.continuous.comp continuous_nVec)
  have hi : Continuous fun ω : Angle => f 0 (sky ω) :=
    h.cont.comp (continuous_const.prodMk continuous_nVec)
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n => boundary T (gated F τ n))
    (f := fun ω => closedLevel T f F τ ω - f 0 (sky ω)) _
    (fun n => (h.gated_stokes τ n).1.aestronglyMeasurable)
    (integrable_skyProb (hd.add h.continuous_graphTerm.norm).continuousOn)
    (fun n => Eventually.of_forall (h.gated_bound τ n))
    (Eventually.of_forall (h.gated_tendsto hτ))
  simp only [(fun n => (h.gated_stokes τ n).2),
    integral_sub (h.integrable_level τ) (integrable_skyProb hi.continuousOn)] at ht
  exact sub_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds)

end Flux

end Maxwell

end RN


end

end NullPenrose.ShearedFit
