module

public import NullPenrose.ShearedComplete.CutBound

/-!
# # Vanishing charged residuals along a sequence of compensated cutoffs

For a sharp infinite experiment take T = 2ⁿ. The total price added by
all the truncations is summable. Tonelli's theorem then gives pointwise
vanishing of the nonnegative radial residual for almost every ray and
almost every affine time.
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


namespace Radiation.Cut

lemma summable_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {G : ℕ → ℝ} (hg : Summable G) (hi : ∀ n, Integrable (F n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] F n) (hb : ∀ n, (∫ x, F n x ∂μ) ≤ G n) :
    ∀ᵐ x ∂μ, Summable (fun n => F n x) := by
  have h (n : ℕ) : (∫ x, ‖F n x‖ ∂μ) ≤ G n := by
    refine (integral_congr_ae ?_).trans_le (hb n)
    filter_upwards [hn n] with x hx
    exact Real.norm_of_nonneg hx
  have hs := hg.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg (F n x))) h
  have he : ∑' n, eLpNorm (F n) 1 μ ≠ ⊤ := by
    simp_rw [fun n => eLpNorm_one_eq_lintegral_eNorm (hi n).aestronglyMeasurable,
      ← fun n => ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl he] with x hx
  exact hx.of_norm

def horizon (n : ℕ) : ℝ := 2^n

lemma positive (n : ℕ) : 0 < horizon n := by unfold horizon; positivity
lemma grows : Tendsto horizon atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)


def Sharp (A : Radiation) (S : D3Smooth) (θ : Voltage) :=
  2*S.toComplete.energy =
    (1-θ.val^2)*S.toComplete.area + 2*θ.val*A.netCharge S.toComplete

structure Family (A : Radiation) (S : D3Smooth) (θ : Voltage) where
  h : A.FluxData S
  C : ℝ
  hb : Bounded S A C
  Z : ℕ → Test θ
  ζ : ℕ → ℂ
  hf : ∀ n, (truncate S A (horizon n)).Matched (augment S (horizon n) C).toComplete
    (regular S A (horizon n) h.smooth) (Z n) (ζ n)

namespace Family

variable {A : Radiation} {S : D3Smooth} {θ : Voltage}

theorem exists_family (h : A.FluxData S) (θ : Voltage) : Nonempty (Family A S θ) := by
  obtain ⟨C,hC⟩ := h.bounded
  have he (n : ℕ) := (truncate S A (horizon n)).fit (augment S (horizon n) C)
    (regular S A (horizon n) h.smooth) θ
  choose Z ζ hf using he
  exact ⟨⟨h,C,hC,Z,ζ,hf⟩⟩

variable (F : Family A S θ)

abbrev data (_F : Family A S θ) (n : ℕ) := truncate S A (horizon n)
abbrev sheet (n : ℕ) := augment S (horizon n) F.C
abbrev smooth (n : ℕ) := regular S A (horizon n) F.h.smooth


abbrev beam (n : ℕ) := (F.data n).beam (F.sheet n).toComplete (F.smooth n) (F.Z n)
abbrev gap (n : ℕ) := (F.data n).gap (F.sheet n).toComplete (F.smooth n) (F.Z n)
abbrev defect (n : ℕ) := (F.data n).remainder (F.sheet n).toComplete (F.smooth n) (F.Z n)

lemma laws (n : ℕ) : (F.data n).Laws (F.sheet n).toComplete (F.Z n) (A.netCharge S.toComplete) :=
  verified (positive n) F.h.smooth F.h.transport F.hb F.h.cone (F.Z n)

lemma gap_nonneg (n : ℕ) (ω : Angle) : 0 ≤ F.gap n ω :=
  (F.data n).gap_nonneg (F.sheet n).toComplete (F.smooth n) (F.Z n) ω (F.laws n)

lemma defect_nonneg (n : ℕ) (ω : Angle) {s : ℝ} (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    0 ≤ F.defect n ω s :=
  (F.data n).remainder_nonneg (F.sheet n).toComplete (F.smooth n) (F.Z n) ω hs
    ((F.laws n).cone ω s hs hn)


variable (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure) (he : Sharp A S θ)

include hl in
lemma squares (n : ℕ) :
    Integrable (F.gap n) skyProb ∧ (∀ ω, IntegrableOn (F.defect n ω) (Ioi 0)) ∧
    2*(F.sheet n).toComplete.energy -
      ((1-θ.val^2)*S.toComplete.area + 2*θ.val*A.netCharge S.toComplete) =
      (1-θ.val^2)*((F.Z n).a - S.toComplete.area)^2/(2*(F.Z n).a) +
        mass2 θ (F.Z n).a/2 * Complex.normSq (F.ζ n) +
        ∫ ω, S.toComplete.lower ω + F.gap n ω ∂skyProb :=
  (F.hf n).squares (Cut.laws F.C hl (positive n)) (F.sheet n).layered.cancellation
    (F.laws n) (cancellation _ (F.sheet n))

include hl hp he in
lemma gap_bound (n : ℕ) :
    (∫ ω, F.gap n ω ∂skyProb) ≤ F.C^2/horizon n := by
  obtain ⟨hi,_,hs⟩ := F.squares hl n
  unfold Sharp at he
  rw [integral_add (Complete.lower_integrable (S := S.toComplete) S.layered.cancellation hl) hi,
    ← he] at hs
  have hb : 2*(F.sheet n).toComplete.energy ≤ 2*S.toComplete.energy + F.C^2/horizon n :=
    Cut.energy F.C hl (positive n)
  have hu : 0 ≤ ∫ ω, S.toComplete.lower ω ∂skyProb := integral_nonneg (Complete.lower_nonneg hp)
  linarith [shift_nonneg (F.Z n) S.toComplete,voltage_loss_nonneg (F.Z n) (F.ζ n)]


include hl hp he in
theorem defect_zero :
    ∀ᵐ ω ∂skyProb, ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0),
      0 < s ∧ s ∉ (S.X ω).cuts ∧ Tendsto (fun n => F.defect n ω s) atTop (𝓝 0) := by
  have hg : Summable (fun n => F.C^2 / horizon n) := by
    simpa only [horizon,div_eq_mul_inv,← inv_pow] using
      (summable_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left (F.C^2)
  have hx := summable_ae (F := F.gap) hg (fun n => (F.squares hl n).1)
    (fun n => Eventually.of_forall (F.gap_nonneg n)) (F.gap_bound hl hp he)
  filter_upwards [hx] with ω hω
  have hy := summable_ae (F := fun n => F.defect n ω) hω
    (fun n => (F.squares hl n).2.1 ω)
    (fun n => ((F.beam n ω).domain_ae).mono fun _ h => F.defect_nonneg n ω h.1 h.2)
    (fun n => le_add_of_nonneg_left (F.beam n ω).loss_nonneg)
  filter_upwards [hy,(F.beam 0 ω).domain_ae] with s hs h
  exact ⟨h.1,h.2,hs.tendsto_atTop_zero⟩

end Family

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
