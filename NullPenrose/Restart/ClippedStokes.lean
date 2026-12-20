module

public import NullPenrose.ShearedComplete.MovingBreak

/-!
# Stokes on a truncated inner interval

A zero trace kills the endpoint derivative at a crossing with the new origin.
The derivative integral remains continuous because its upper limit is continuous.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport
open NullPenrose.ShearedSkyTransport (divZS)

variable {U : Set V3} {T : V3 → ℝ} {F : ℝ → V3 → V3}

lemma Regular.clipped_deriv {x : V3} (hF : Regular U F) (hx : U ∈ 𝓝 x)
    (hT : ContDiff ℝ 1 T) (hz : F (T x) x = 0) :
    HasFDerivAt (fun y => ∫ s in (0:ℝ)..max 0 (T y), F s y)
      (∫ s in (0:ℝ)..max 0 (T x), fderiv ℝ (F s) x) x := by
  rcases lt_trichotomy (T x) 0 with h | h | h
  · rw [max_eq_left h.le,intervalIntegral.integral_same]
    apply (hasFDerivAt_const (𝕜 := ℝ) (0:V3) x).congr_of_eventuallyEq
    filter_upwards [hT.continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
    simp [max_eq_left (le_of_lt hy)]
  · have hd := (hF.moving_deriv hx hT h.ge hz).isLittleO
    simp only [h,intervalIntegral.integral_same,zero_apply,sub_zero] at hd
    apply HasFDerivAt.of_isLittleO
    simp only [h,max_self,intervalIntegral.integral_same,zero_apply,sub_zero]
    apply Asymptotics.IsBigO.trans_isLittleO _ hd
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with y
    rcases le_total (T y) 0 with hy | hy
    · simp [max_eq_left hy]
    · simp [max_eq_right hy]
  · rw [max_eq_right h.le]
    apply (hF.moving_deriv hx hT h.le hz).congr_of_eventuallyEq
    filter_upwards [hT.continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
    simp [max_eq_right (le_of_lt hy)]


/-- The moving-boundary divergence still integrates to zero when the graph
vanishes on any closed subset, including a non-smooth crossing set. -/
theorem clipped_stokes
    (hU : ∀ θ φ, U ∈ 𝓝 (nVec θ φ)) (hF : Regular U F) (hT : ContDiff ℝ 1 T)
    (hz : ∀ θ φ, F (T (nVec θ φ)) (nVec θ φ) = 0)
    (htan : ∀ s, 0 ≤ s → ∀ θ φ, s ≤ T (nVec θ φ) → F s (nVec θ φ) ⬝ᵥ nVec θ φ = 0) :
    Integrable (fun ω : ℝ × ℝ =>
      ∫ s in (0:ℝ)..max 0 (T (nVec ω.1 ω.2)), divZS F s ω) skyProb ∧
    (∫ ω : ℝ × ℝ, (∫ s in (0:ℝ)..max 0 (T (nVec ω.1 ω.2)), divZS F s ω) ∂skyProb) = 0 := by
  let A (x : V3) := ∫ s in (0:ℝ)..max 0 (T x), F s x
  let D (x : V3) := ∫ s in (0:ℝ)..max 0 (T x), fderiv ℝ (F s) x
  let H (θ φ : ℝ) := D (nVec θ φ)
  have hd : ∀ θ φ, HasFDerivAt A (H θ φ) (nVec θ φ) := fun θ φ =>
    hF.clipped_deriv (hU θ φ) hT (hz θ φ)
  have ht : ∀ θ φ, A (nVec θ φ) ⬝ᵥ nVec θ φ = 0 := by
    intro θ φ
    have hc := hF.slice (mem_of_mem_nhds (hU θ φ))
    unfold A
    rw [integral_dot (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le (le_max_left _ _)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    exact htan s hs.1.le θ φ ((le_max_iff.mp hs.2).resolve_left hs.1.not_ge)
  have hD : ContinuousOn D U :=
    continuousOn_primitive (F := fun t x => fderiv ℝ (F t) x) hF.derivative
      (continuous_const.max hT.continuous).continuousOn 0
  have hH : Continuous fun p : ℝ × ℝ => H p.1 p.2 :=
    hD.comp_continuous continuous_nVec (fun p => mem_of_mem_nhds (hU p.1 p.2))
  have he : (fun ω : ℝ × ℝ => ∫ s in (0:ℝ)..max 0 (T (nVec ω.1 ω.2)), divZS F s ω) =
      fun ω => divD H ω.1 ω.2 := by
    funext ω
    exact (integral_div (hF.dslice (mem_of_mem_nhds (hU ω.1 ω.2))) 0 _
      (eθ ω.1 ω.2) (eφ ω.1 ω.2)).symm
  rw [he]
  have htθ := hH.clm_apply continuous_eθ
  have htφ := hH.clm_apply continuous_eφ
  exact ⟨integrable_skyProb (((htθ.dotProduct continuous_eθ).add
    (htφ.dotProduct continuous_eφ)).continuousOn),
    integral_divD_skyProb hd htθ htφ ht⟩

end

end NullPenrose.Characteristic.Momentum
