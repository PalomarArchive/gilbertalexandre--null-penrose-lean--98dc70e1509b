module

public import NullPenrose.ShearedComplete.MovingBreak

/-!
# Stokes on a finite cylinder with nonzero terminal current

The angular primitive has a graph term in its derivative. Keeping this
term gives exactly the flux of the closed two-form on the tilted cut.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SkyTransport
open NullPenrose.ShearedSkyTransport (divZS)

section Integrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set V3} {F : ℝ → V3 → E} {T : V3 → ℝ} {x : V3}

/-- Leibniz rule up to a graph without a boundary condition on the integrand. -/
theorem Regular.leibniz [CompleteSpace E] (hF : Regular U F) (hx : U ∈ 𝓝 x)
    (hT : ContDiff ℝ 1 T) (ht : 0 ≤ T x) :
    HasFDerivAt (fun y => ∫ s in (0:ℝ)..T y, F s y)
      ((∫ s in (0:ℝ)..T x, fderiv ℝ (F s) x) +
        (fderiv ℝ T x).smulRight (F (T x) x)) x := by
  let c := F (T x) x
  have he := endpoint_deriv (F := fun t y => F t y - c) hx
    (hF.continuous.sub continuousOn_const) hT (sub_self c)
  have hc := ((hT.differentiable one_ne_zero x).hasFDerivAt.sub_const (T x)).smul_const c
  have h := (hF.fixed_deriv hx ht).add (he.add hc)
  rw [zero_add] at h
  refine h.congr_of_eventuallyEq (eventually_of_mem hx fun y hy => ?_)
  have hy' := hF.slice hy
  change (∫ s in (0:ℝ)..T y, F s y) =
    (∫ s in (0:ℝ)..T x, F s y) + ((∫ s in T x..T y, F s y - c) + (T y - T x) • c)
  rw [intervalIntegral.integral_sub (hy'.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_add_cancel]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hy'.intervalIntegrable _ _) (hy'.intervalIntegrable _ _)).symm

end Integrals

def graphTerm (T : V3 → ℝ) (F : ℝ → V3 → V3) (ω : ℝ × ℝ) :=
  let x := nVec ω.1 ω.2
  let v := F (T x) x
  fderiv ℝ T x (eθ ω.1 ω.2) * (v ⬝ᵥ eθ ω.1 ω.2) +
    fderiv ℝ T x (eφ ω.1 ω.2) * (v ⬝ᵥ eφ ω.1 ω.2)

theorem stokes_graph {F : ℝ → V3 → V3} {U : Set V3} {T : V3 → ℝ}
    (hU : ∀ θ φ, U ∈ 𝓝 (nVec θ φ)) (hF : Regular U F) (hT : ContDiff ℝ 1 T)
    (hpos : ∀ θ φ, 0 ≤ T (nVec θ φ))
    (htan : ∀ s, 0 ≤ s → ∀ θ φ, s ≤ T (nVec θ φ) → F s (nVec θ φ) ⬝ᵥ nVec θ φ = 0) :
    let B := fun ω : ℝ × ℝ =>
      (∫ s in (0:ℝ)..T (nVec ω.1 ω.2), divZS F s ω) + graphTerm T F ω
    Integrable B skyProb ∧ (∫ ω, B ω ∂skyProb) = 0 := by
  let A (x : V3) := ∫ s in (0:ℝ)..T x, F s x
  let D (x : V3) := ∫ s in (0:ℝ)..T x, fderiv ℝ (F s) x
  let H (θ φ : ℝ) :=
    let x := nVec θ φ
    D x + (fderiv ℝ T x).smulRight (F (T x) x)
  have hd : ∀ θ φ, HasFDerivAt A (H θ φ) (nVec θ φ) := fun θ φ =>
    hF.leibniz (hU θ φ) hT (hpos θ φ)
  have ht : ∀ θ φ, A (nVec θ φ) ⬝ᵥ nVec θ φ = 0 := by
    intro θ φ
    have hc := hF.slice (mem_of_mem_nhds (hU θ φ))
    unfold A
    rw [integral_dot (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le (hpos θ φ)]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs => htan s hs.1.le θ φ hs.2)]
    simp
  have hD : ContinuousOn D U :=
    continuousOn_primitive (F := fun t x => fderiv ℝ (F t) x) hF.derivative
      hT.continuous.continuousOn 0
  have hH : Continuous fun p : ℝ × ℝ => H p.1 p.2 :=
    by
      have h₁ := hD.comp_continuous continuous_nVec (fun p => mem_of_mem_nhds (hU p.1 p.2))
      have h₂ := hF.continuous.comp_continuous
        (continuous_nVec.prodMk (hT.continuous.comp continuous_nVec))
        (fun p => ⟨mem_of_mem_nhds (hU p.1 p.2), trivial⟩)
      have h₃ := (hT.continuous_fderiv one_ne_zero).comp continuous_nVec
      refine continuous_clm_apply.mpr fun u => ?_
      exact (h₁.clm_apply continuous_const).add ((h₃.clm_apply continuous_const).smul h₂)
  have he : (fun ω : ℝ × ℝ =>
      (∫ s in (0:ℝ)..T (nVec ω.1 ω.2), divZS F s ω) + graphTerm T F ω) =
      fun ω => divD H ω.1 ω.2 := by
    funext ω
    have hi : D (nVec ω.1 ω.2) (eθ ω.1 ω.2) ⬝ᵥ eθ ω.1 ω.2 +
        D (nVec ω.1 ω.2) (eφ ω.1 ω.2) ⬝ᵥ eφ ω.1 ω.2 =
        ∫ s in (0:ℝ)..T (nVec ω.1 ω.2), divZS F s ω :=
      integral_div (hF.dslice (mem_of_mem_nhds (hU ω.1 ω.2))) 0 _ _ _
    rw [← hi]
    simp only [divD,H,graphTerm,add_apply,ContinuousLinearMap.smulRight_apply,
      add_dotProduct,smul_dotProduct,smul_eq_mul]
    ring
  rw [he]
  have htθ := hH.clm_apply continuous_eθ
  have htφ := hH.clm_apply continuous_eφ
  exact ⟨integrable_skyProb (((htθ.dotProduct continuous_eθ).add
    (htφ.dotProduct continuous_eφ)).continuousOn),
    integral_divD_skyProb hd htθ htφ ht⟩

end

end NullPenrose.Characteristic.Momentum
