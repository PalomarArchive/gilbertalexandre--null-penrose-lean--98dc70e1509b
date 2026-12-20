module

public import NullPenrose.ShearedComplete.D3IntrinsicCost

/-!
# Pointwise vanishing of all losses from equality in the average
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


namespace Layered

variable (S : Layered) (Z : Test uncharged) (C : ℝ) (ω : Angle)

def principal :=
  Z.a/2 - S.u (sky ω) + Z.correction ω - divS Z.b ω.1 ω.2 +
    (S.X ω).ρ 0 / (2*Z.a)

def endpoint :=
  S.principal Z ω +
    (∑ i, ∫ t in Ioi (0:ℝ), Patch.divergence (S.atlas.P i) Z ω t) +
    C * ∫ t in Ioi (0:ℝ), Z.majorant ω t

def positiveCost (s : ℝ) :=
  S.toComplete.price ω s - S.atlas.B.divergence Z S.u ω s + C*Z.majorant ω s

lemma principal_eq (hf : S.toComplete.Matched Z 0) :
    S.principal Z ω =
      (S.toComplete.beam Z ω).operatorFar - (S.toComplete.beam Z ω).loss +
        (S.X ω).ρ 0 / (2*Z.a) := by
  rw [principal,Beam.operatorFar,hf.plus ω,S.toComplete.beam_c,
    S.toComplete.beam_L,Test.correction,
    show (S.toComplete.beam Z ω).θ.val = 0 from rfl,
    show (S.toComplete.beam Z ω).a = Z.a from rfl,
    show (S.toComplete.beam Z ω).u = S.u (sky ω) from S.radius ω,
    show (S.toComplete.beam Z ω).H = Z.H ω from rfl,Z.plus_H]
  simp [pair]
  ring


lemma principal_limit {w : ℕ → Angle}
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => S.principal Z (w n)) atTop (𝓝 (S.principal Z ω)) :=
  (((tendsto_const_nhds.sub ((S.delay.continuous.tendsto _).comp hw)).add
    (Z.tendsto_correction hw)).sub (Z.tendsto_divergence hw)).add
      ((S.tendsto_area hw le_rfl).div_const _)

lemma endpoint_limit {w : ℕ → Angle}
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => S.endpoint Z C (w n)) atTop (𝓝 (S.endpoint Z C ω)) :=
  ((S.principal_limit Z ω hw).add
    (tendsto_finsetSum _ fun i _ => Z.tendsto_patch (S.atlas.P i) hw)).add
      ((Z.tendsto_majorant_int hw).const_mul C)

lemma integral_eq (hl : S.toComplete.Laws) (hf : S.toComplete.Matched Z 0) :
    IntegrableOn (S.positiveCost Z C ω) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), S.positiveCost Z C ω t) =
      S.endpoint Z C ω + S.toComplete.gap Z ω := by
  have hb := (S.atlas.B.transport Z S.delay).1 ω
  have hp (i : Fin S.atlas.n) (_ : i ∈ Finset.univ) :=
    Patch.radial (S.atlas.P i) Z ω
  have hm : IntegrableOn (Z.majorant ω) (Ioi 0) := ((Z.domain ω).massKernel_shift 1).1
  have hr := (S.toComplete.radial Z ω hl S.slow (S.cancellation.radial Z ω)).2
  rw [integral_congr_ae (S.angular_ae Z ω)] at hr
  simp only [Layers.divergence] at hr
  rw [integral_add hb (integrable_finsetSum _ hp),integral_finsetSum _ hp] at hr
  have hz := Integrable.const_mul hm C
  refine ⟨((hl.radial ω).fun_sub hb).fun_add hz,?_⟩
  simp only [positiveCost,endpoint]
  rw [integral_add ((hl.radial ω).fun_sub hb) hz,integral_sub (hl.radial ω) hb,
    integral_const_mul,S.principal_eq Z ω hf]
  rw [Complete.cost] at hr
  linarith


lemma positive_ae (hl : S.toComplete.Laws)
    (hC : ∀ η t, 0 < t → |S.atlas.B.divergence Z S.u η t| ≤ C*Z.majorant η t) :
    0 ≤ᵐ[MeasureTheory.volume.restrict (Ioi 0)] S.positiveCost Z C ω := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_off_finite (S.X ω).finite] with t ht hn
  have hρ := ((S.X ω).ρ_pos (le_of_lt ht)).le
  have hp : 0 ≤ S.toComplete.price ω t :=
    add_nonneg (div_nonneg (sq_nonnegative _) hρ) (mul_nonneg hρ (hl.cone ω t ht hn).1)
  rw [Pi.zero_apply,positiveCost]
  linarith [(le_abs_self _).trans (hC ω t ht)]

lemma positive_limit (hW : S.RegularField S.W) (he : S.RegularField S.e) {w : ℕ → Angle}
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi 0),
      Tendsto (fun n => S.positiveCost Z C (w n) t) atTop (𝓝 (S.positiveCost Z C ω t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_off_finite (S.X ω).finite] with t ht hn
  exact ((S.tendsto_price hW he hw ht hn).sub
    (Z.tendsto_div (S.atlas.B.regular Z S.delay) hw t)).add
      ((Z.tendsto_majorant hw t (le_of_lt ht)).const_mul C)


/-- A jump along a graph does not obstruct the all-sky equality result.
The positive part of the cost admits Fatou's estimate, while the smooth
divergence is controlled by the integrable comparison transport kernel. -/
theorem exact_all (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (hW : S.RegularField S.W) (he : S.RegularField S.e)
    (hf : S.toComplete.Matched Z 0)
    (h : 2*S.toComplete.energy = S.toComplete.area) :
    S.toComplete.Exact Z ω := by
  obtain ⟨C,hC⟩ := S.atlas.B.majorant Z S.delay
  have hz := (hf.gap_zero hl S.cancellation hp h).2.2.2
  refine S.toComplete.exact_of_gap Z ω hl S.cancellation (hf.plus ω) ?_
  exact zero_gap (F := S.positiveCost Z C) (H := S.endpoint Z C)
    (fun η => (S.integral_eq Z C η hl hf).1) (fun η => S.positive_ae Z C η hl hC)
    (fun η _ => S.positive_limit Z C η hW he)
    (fun η _ => S.endpoint_limit Z C η) (fun η => (S.integral_eq Z C η hl hf).2)
    (fun η => S.toComplete.gap_nonneg Z η hl) hz ω

end Layered

end RN


end

end NullPenrose.ShearedFit
