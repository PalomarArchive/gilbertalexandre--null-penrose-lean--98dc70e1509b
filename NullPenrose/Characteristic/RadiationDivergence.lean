module

public import NullPenrose.Characteristic.RadiationPotential

/-!
# Sky divergence for an outgoing electromagnetic field

The C² bound on the conformal data gives one inverse power of affine distance
for the current and its divergence. Multiplication by the test potential gains
a second power uniformly over the sky.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential.Unconditional
open Polar FiniteInequality

namespace RN

open NullPenrose.ShearedSkyTransport (divZS)

namespace Radiation

variable {A : Radiation} {θ : Voltage} (Z : Test θ) (h : A.Regular)

def displacement (A : Radiation) := Maxwell.current A.star

def weightedCurrent (A : Radiation) :=
  Maxwell.weighted (Maxwell.potential Z) A.displacement 0

include h

lemma Regular.displacement_reg : Momentum.Regular univ A.displacement := by
  refine Maxwell.regular_of_smooth (ψ := A.displacement) (r := id) continuous_id ?_
  intro s x _
  exact (crossBL.isBoundedBilinearMap.contDiff.comp (h.smooth.prodMk contDiff_snd)).contDiffAt

lemma Regular.current_decay :
    ∃ C, 0 ≤ C ∧ ∀ ω s, 0 ≤ s →
      ‖A.displacement s (sky ω)‖ ≤ C/(1+s) ∧ |divZS A.displacement s ω| ≤ C/(1+s) := by
  have hc : Controlled (fun s x => (1+s) • A.displacement s x) := by
    have he : (fun s x => (1+s) • A.displacement s x) =
        fun s x => crossProduct (A.weighted s x) x := by
      ext s x
      simp [displacement,Maxwell.current,weighted]
    rw [he]
    exact (Controlled.static (k := fun p : V3 × V3 => crossProduct p.1 p.2)
      crossBL.isBoundedBilinearMap.contDiff).comp
        (h.bound.prod (Controlled.static contDiff_id))
  obtain ⟨C,hC,hc⟩ := hc.bound _ isCompact_S2
  refine ⟨6*C,by linarith,fun ω s hs => ?_⟩
  have ht : 0 < 1+s := by positivity
  have hf := hc s hs (sky ω) (nVec_dot_self _ _)
  constructor
  · have hv := hf.val
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hv
    exact (le_div_iff₀' ht).mpr (by linarith)
  have hd : ‖fderiv ℝ (A.displacement s) (sky ω)‖ ≤ C/(1+s) := by
    have hn := hf.fst
    change ‖fderiv ℝ ((1+s) • A.displacement s) (sky ω)‖ ≤ C at hn
    rw [fderiv_const_smul (h.displacement_reg.diff _ _ trivial),norm_smul,
      Real.norm_eq_abs,abs_of_pos ht] at hn
    exact (le_div_iff₀' ht).mpr hn
  have he (i : Fin 2) : |fderiv ℝ (A.displacement s) (sky ω) (axes ω i) ⬝ᵥ axes ω i| ≤
      3*(C/(1+s)) := by
    have hu := unit_basis (axes_frame ω) i
    exact (dot_bound hu).trans (mul_le_mul_of_nonneg_left
      (((fderiv ℝ (A.displacement s) (sky ω)).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hd)) (by norm_num))
  refine (abs_add_le ..).trans ((add_le_add (he 0) (he 1)).trans ?_)
  exact (show 3*(C/(1+s))+3*(C/(1+s)) = 6*C/(1+s) by ring).le

lemma Regular.weighted_reg :
    Momentum.Regular (Maxwell.domain Z) (weightedCurrent Z A) :=
  Maxwell.regular_weighted (Maxwell.φ_regular Z) h.displacement_reg _

lemma Regular.divergence (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    divZS (weightedCurrent Z A) s ω =
      Z.φ s (sky ω) * divZS A.displacement s ω +
        Maxwell.angular (Z.φ s) (A.displacement s (sky ω)) ω := by
  rw [weightedCurrent, Maxwell.div_weighted (Maxwell.φ_regular Z) h.displacement_reg
    _ _ _ (Z.domain ω).lt, Maxwell.potential,sub_zero,max_eq_left hs,max_eq_left hs]

lemma Regular.weighted_decay :
    ∃ C : ℝ, ∀ ω s, 0 < s → |divZS (weightedCurrent Z A) s ω| ≤ C/(1+s)^2 := by
  obtain ⟨C,hC,hc⟩ := h.current_decay
  obtain ⟨B,hB,hb⟩ := Z.potential_decay
  refine ⟨2*B*C,fun ω s hs => ?_⟩
  obtain ⟨hf,hd⟩ := hc ω s hs.le
  obtain ⟨hv,hg,_⟩ := hb ω s hs.le
  rw [h.divergence Z ω hs.le,Maxwell.angular_tangent _ _
    (show A.displacement s (sky ω) ⬝ᵥ sky ω = 0 from Maxwell.current_tan ..)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,← Real.norm_eq_abs (fderiv ℝ (Z.φ s) (sky ω) (A.displacement s (sky ω)))]
  exact (add_le_add (mul_le_mul hv hd (abs_nonneg _) (by positivity))
    (((fderiv ℝ _ _).le_opNorm _).trans
      (mul_le_mul hg hf (norm_nonneg _) (by positivity)))).trans
        (show B/(1+s)*(C/(1+s))+B/(1+s)*(C/(1+s)) = 2*B*C/(1+s)^2 by field_simp; ring).le

lemma Regular.cancellation :
    (∀ ω, IntegrableOn (fun s => divZS (weightedCurrent Z A) s ω) (Ioi 0)) ∧
    HasMean (fun ω => ∫ s in Ioi (0:ℝ), divZS (weightedCurrent Z A) s ω) 0 := by
  obtain ⟨hi,hf⟩ := Tail.angular_integral
    (F := fun ω s => divZS (weightedCurrent Z A) s ω)
    (Z.div_cont (h.weighted_reg Z)).continuousOn (h.weighted_decay Z)
  refine ⟨hi,hf.integral_prod_left,?_⟩
  rw [integral_integral_swap hf]
  apply integral_eq_zero_of_ae
  filter_upwards with t
  exact Z.div_zero (h.weighted_reg Z) t (fun ω => by
    change (Maxwell.potential Z (max (t-0) 0) (sky ω) • Maxwell.current A.star t (sky ω)) ⬝ᵥ sky ω = 0
    rw [smul_dotProduct,Maxwell.current_tan,smul_zero])

end Radiation

end RN

end

end NullPenrose.ShearedFit
