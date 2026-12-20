module

public import NullPenrose.Restart.PulseExcess
public import NullPenrose.Restart.LayerInvariant

/-!
# Bounds on the electric pulse energy, dipole and invariant mass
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Amplitude

variable (C : Amplitude) (Q ν : ℝ)

/-- Doubled aspect on every round section after the pulse. -/
def aspect (δ θ _φ : ℝ) := phiQ ν Q C.b + δ*C.excess Q ν (δ,cos θ)

theorem aspect_energy (δ : ℝ) :
    SkyMomentum.energy (C.aspect Q ν δ) =
      phiQ ν Q C.b / 2 + δ*C.excessMean Q ν δ := by
  have hc : Continuous (fun x => C.excess Q ν (δ,x)) :=
    (C.excess_smooth Q ν).continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun η : Angle => δ*C.excess Q ν (δ,cos η.1)) skyProb :=
    integrable_skyProb (continuous_const.mul
      (hc.comp (Real.continuous_cos.comp continuous_fst))).continuousOn
  rw [SkyMomentum.energy]
  unfold aspect
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,
    one_smul,integral_const_mul,ZonalCaps.zonal_mean_north hc,excessMean]
  ring

theorem aspect_dipole (δ : ℝ) :
    SkyMomentum.dipole (C.aspect Q ν δ) =
      δ • SkyMomentum.dipole (fun θ _ => C.excess Q ν (δ,cos θ)) := by
  let k := phiQ ν Q C.b
  let F := fun θ (_ : ℝ) => C.excess Q ν (δ,cos θ)
  have hc : C2 F := (C.excess_smooth Q ν).continuous.comp
    (continuous_const.prodMk (Real.continuous_cos.comp continuous_fst))
  have he : C.aspect Q ν δ = fun θ φ => k + δ*F θ φ := rfl
  rw [he]
  calc
    _ = SkyMomentum.dipole (fun _ _ => k) + δ • SkyMomentum.dipole F := by
      unfold SkyMomentum.dipole
      simp_rw [add_smul,mul_smul]
      erw [integral_add (SkyMomentum.int_dipole (F := fun _ _ => k) continuous_const)
        ((SkyMomentum.int_dipole hc).smul δ),integral_smul δ,smul_add,smul_comm δ]
    _ = _ := by rw [Layer.dipole_const,zero_add]

theorem uniform_bounds :
    ∃ K > 0, ∀ δ ∈ Icc (0:ℝ) 1,
      |C.excessMean Q ν δ| ≤ K ∧
      ‖SkyMomentum.dipole (C.aspect Q ν δ)‖ ≤ δ*K ∧
      ∀ θ φ, |C.aspect Q ν δ θ φ - phiQ ν Q C.b| ≤ δ*K := by
  obtain ⟨k,hk,h⟩ := C.uniform_excess Q ν
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((C.excessMean_cont Q ν).continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨max k b,hk.trans_le (le_max_left _ _),fun δ hδ => ⟨(hb δ hδ).trans
    (le_max_right _ _),?_,?_⟩⟩
  · rw [C.aspect_dipole,norm_smul,Real.norm_of_nonneg hδ.1,SkyMomentum.dipole,norm_smul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) hδ.1
    have hh : ‖∫ η : Angle, C.excess Q ν (δ,cos η.1) •
        (WithLp.toLp 2 (nVec η.1 η.2) : FiniteInequality.E3) ∂skyProb‖ ≤ k := by
      simpa only [probReal_univ,mul_one] using
        (norm_integral_le_of_norm_le_const (μ := skyProb) (C := k)
          (f := fun η : Angle => C.excess Q ν (δ,cos η.1) •
            (WithLp.toLp 2 (nVec η.1 η.2) : FiniteInequality.E3))
          (Eventually.of_forall fun η => by
            rw [norm_smul,norm_toLp_nVec,mul_one,Real.norm_eq_abs]
            exact h δ hδ _ ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩))
    rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  · intro θ φ
    rw [aspect,add_sub_cancel_left,abs_mul,abs_of_nonneg hδ.1]
    exact mul_le_mul_of_nonneg_left ((h δ hδ _ ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩).trans
      (le_max_left _ _)) hδ.1


theorem limit (hν : 0 ≤ ν) :
    Tendsto (fun δ => SkyMomentum.energy (C.aspect Q ν δ)) (𝓝[>] 0)
      (𝓝 (phiQ ν Q C.b / 2)) ∧
    Tendsto (fun δ => SkyMomentum.dipole (C.aspect Q ν δ)) (𝓝[>] 0)
      (𝓝 0) ∧
    Tendsto (fun δ => Layer.invariantMass (C.aspect Q ν δ)) (𝓝[>] 0)
      (𝓝 (phiQ ν Q C.b / 2)) := by
  have he : Tendsto (fun δ => SkyMomentum.energy (C.aspect Q ν δ)) (𝓝[>] 0)
      (𝓝 (phiQ ν Q C.b / 2)) := by
    simp_rw [C.aspect_energy]
    simpa only [Pi.add_apply,zero_mul,add_zero] using! ((continuous_const.add
      (continuous_id.mul (C.excessMean_cont Q ν)) :
        Continuous (fun δ => phiQ ν Q C.b/2 + δ*C.excessMean Q ν δ)).continuousWithinAt
          (s := Ioi 0) (x := 0)).tendsto
  have hd : Tendsto (fun δ => SkyMomentum.dipole (C.aspect Q ν δ)) (𝓝[>] 0)
      (𝓝 0) := by
    obtain ⟨K,_,hK⟩ := C.uniform_bounds Q ν
    apply squeeze_zero_norm' (a := fun δ => δ*K)
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
        with δ hδ hδ'
      exact (hK δ ⟨le_of_lt hδ,le_of_lt hδ'⟩).2.1
    · have hc : Continuous (fun δ : ℝ => δ*K) := continuous_id.mul continuous_const
      simpa only [zero_mul] using (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have hp : 0 ≤ phiQ ν Q C.b / 2 := by
    have := C.b_pos
    unfold phiQ
    positivity
  refine ⟨he,hd,?_⟩
  simpa only [Layer.invariantMass,norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero,
    Real.sqrt_sq hp] using ((he.pow 2).sub (hd.norm.pow 2)).sqrt


theorem layer_estimates (hν : 0 ≤ ν) (hQ : Q ≠ 0) :
    ∃ c > 0, ∃ K > 0, ∀ δ ∈ Icc (0:ℝ) 1,
      c*δ ≤ SkyMomentum.energy (C.aspect Q ν δ) - phiQ ν Q C.b / 2 ∧
      SkyMomentum.energy (C.aspect Q ν δ) - phiQ ν Q C.b / 2 ≤ K*δ ∧
      ‖SkyMomentum.dipole (C.aspect Q ν δ)‖ ≤ K*δ ∧
      ∀ θ φ, |C.aspect Q ν δ θ φ - phiQ ν Q C.b| ≤ K*δ := by
  obtain ⟨c,hc,h⟩ := C.linear_gap Q ν hν hQ
  obtain ⟨K,hK,hb⟩ := C.uniform_bounds Q ν
  refine ⟨c,hc,K,hK,fun δ hδ => ?_⟩
  rw [C.aspect_energy,add_sub_cancel_left,mul_comm c,mul_comm K]
  exact ⟨mul_le_mul_of_nonneg_left (h δ hδ) hδ.1,mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hb δ hδ).1) hδ.1,(hb δ hδ).2⟩

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
