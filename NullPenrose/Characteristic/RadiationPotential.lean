module

public import NullPenrose.ShearedComplete.RadiationDecay
public import NullPenrose.ShearedComplete.RadiationData
public import NullPenrose.ShearedComplete.D3Transport

/-!
# Decay of the Coulomb potential and its angular gradient

Compactification controls the critical reciprocal even on the zero-impact
ray. All bounds below hold on the entire comparison sky.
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



namespace Test

variable {θ : Voltage} (Z : Test θ)

def reduced (s : ℝ) (x : V3) := Z.a / Z.radius s x

lemma reduced_diff (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    DifferentiableAt ℝ (Z.reduced s) (sky ω) := by
  have h : DifferentiableAt ℝ (Z.radius s) (sky ω) :=
    ((Z.smooth_radius hs (show sky ω ∈ S2 from nVec_dot_self _ _)).differentiableAt
      (by norm_num)).comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
  have he : Z.reduced s = fun x => Z.a * (Z.radius s x)⁻¹ := by
    ext x
    simp [reduced,div_eq_mul_inv]
  rw [he]
  exact (h.inv ((Z.domain ω).pos hs).ne').const_mul Z.a

lemma reduced_decay :
    ∃ C, 0 ≤ C ∧ ∀ ω s, 0 ≤ s →
      |Z.reduced s (sky ω)| ≤ C/(1+s) ∧ ‖fderiv ℝ (Z.reduced s) (sky ω)‖ ≤ C/(1+s) := by
  let input (x : V3) := (x,Z.b x)
  let params (x : V3) := (Z.a,input x)
  have hi : ContDiff ℝ 2 input := contDiff_id.prodMk Z.hb
  have hc : Continuous params := continuous_const.prodMk hi.continuous
  have hk := isCompact_S2.image hc
  have hp : ∀ q ∈ params '' S2, Sub θ q.1 (impact q.2) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨φ,ψ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    exact Z.domain (φ,ψ)
  obtain ⟨C,hC,hc⟩ := Compact.bounded_weights (G := Compact.gain θ)
    (fun _ => Compact.smooth_gain) hk hp
  obtain ⟨B,hB,hb⟩ := JetBound.on_compact isCompact_S2 hi
  have hC' := zero_le_one.trans hC
  have hB' := zero_le_one.trans hB
  refine ⟨C*B+C*B*B,by positivity,fun ω s hs => ?_⟩
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  have hu : params (sky ω) ∈ params '' S2 := ⟨_,hx,rfl⟩
  have hr : Sub θ Z.a (impact (input (sky ω))) := Z.domain ω
  have hv := (hc s hs _ hu).comp (f := input) (x := sky ω) (hb _ hx) hB hC hi.contDiffAt
    ((Compact.smooth_gain (Compact.params_mem hr hs)).comp _ (Compact.smooth_params hr hs))
  have he : (Compact.gain θ ∘ Compact.params θ Z.a s) ∘ input =ᶠ[𝓝 (sky ω)]
      fun x => (1+s) * Z.reduced s x := by
    filter_upwards [(Maxwell.voltage_weight Z).domain ω] with x hx
    have h : Sub θ Z.a (Z.y x) := ⟨Z.ha,dot_self_nonneg' _,hx⟩
    exact h.reciprocal_gain hs
  have hd := Z.reduced_diff ω hs
  have ht : 0 < 1+s := by positivity
  constructor
  · have hn := hv.val
    change ‖((Compact.gain θ ∘ Compact.params θ Z.a s) ∘ input) (sky ω)‖ ≤ _ at hn
    rw [he.eq_of_nhds,Real.norm_eq_abs,abs_mul,abs_of_pos ht] at hn
    exact (le_div_iff₀' ht).mpr hn
  · have hn := hv.fst
    change ‖fderiv ℝ ((Compact.gain θ ∘ Compact.params θ Z.a s) ∘ input) (sky ω)‖ ≤ _ at hn
    rw [he.fderiv_eq,fderiv_const_mul hd,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hn
    exact (le_div_iff₀' ht).mpr hn

lemma potential_decay :
    ∃ C, 0 ≤ C ∧ ∀ ω s, 0 ≤ s →
      |Z.φ s (sky ω)| ≤ C/(1+s) ∧ ‖fderiv ℝ (Z.φ s) (sky ω)‖ ≤ C/(1+s) ∧
        |Z.φ₁ s (sky ω)| ≤ (C^2/Z.a)/(1+s)^2 := by
  obtain ⟨C,hC,h⟩ := Z.reduced_decay
  refine ⟨C,hC,fun ω s hs => ?_⟩
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  have ha := Z.ha
  have hr : 0 < Z.radius s (sky ω) := (Z.domain ω).pos hs
  have ht := θ.prop.1
  have hθ : |-θ.val| ≤ 1 := by rw [abs_neg,abs_of_nonneg ht]; exact θ.prop.2
  have he : Z.φ s = fun x => -θ.val * Z.reduced s x := by
    ext x
    simp only [φ,reduced,charge]
    ring
  have hd := Z.reduced_diff ω hs
  obtain ⟨hv,hf⟩ := h ω s hs
  rw [he,abs_mul,fderiv_const_mul hd,norm_smul,Real.norm_eq_abs]
  refine ⟨(mul_le_of_le_one_left (abs_nonneg _) hθ).trans hv,
    (mul_le_of_le_one_left (norm_nonneg _) hθ).trans hf,?_⟩
  rw [abs_of_nonneg (Z.φ₁_nonneg hs hx),φ₁,q₀,charge]
  refine (mul_le_of_le_one_right (by positivity)
    ((Z.domain ω).D_le ((Z.domain ω).ge hs))).trans ?_
  have hn := (sq_le_sq.mpr (hv.trans (le_abs_self _)))
  rw [reduced,div_pow,div_pow] at hn
  calc
    _ ≤ Z.a / Z.radius s (sky ω)^2 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left ha.le θ.prop.2) (by positivity)
    _ = (Z.a^2 / Z.radius s (sky ω)^2)/Z.a := by field_simp
    _ ≤ _ := by rw [div_right_comm (C^2)]; gcongr

end Test



end RN

end

end NullPenrose.ShearedFit
