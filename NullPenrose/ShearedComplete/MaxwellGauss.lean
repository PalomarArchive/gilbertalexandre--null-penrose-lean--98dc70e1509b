module

public import NullPenrose.ShearedComplete.MaxwellCylinder

/-!
# Weighted Gauss law on a cut cone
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

def onGraph (T : V3 → ℝ) (f : ℝ → V3 → ℝ) (F : ℝ → V3 → V3) (ω : Angle) :=
  f (T (sky ω)) (sky ω) + graphTerm T F ω

def boundary (T : V3 → ℝ) (F : ℝ → V3 → V3) (ω : Angle) :=
  (∫ s in (0:ℝ)..T (sky ω), divZS F s ω) + graphTerm T F ω

variable {T : V3 → ℝ} {f ψ a : ℝ → V3 → ℝ} {F : ℝ → V3 → V3} {U : Set V3} {m τ : ℝ}
  {W : Angle → ℝ → ℝ}

structure Work (T : V3 → ℝ) (f ψ a : ℝ → V3 → ℝ) (F : ℝ → V3 → V3)
    (τ : ℝ) (W : Angle → ℝ → ℝ) : Prop where
  inside : ∀ ω u, 0 < u → τ+u < T (sky ω) → W ω u = interior f ψ a F τ ω u
  outside : ∀ ω u, 0 < u → T (sky ω) < τ+u → W ω u = a u (sky ω) * onGraph T f F ω

namespace Flux

variable (h : Flux T f F) (w : Weight U ψ a m) (r : Work T f ψ a F τ W)
include h w r

/-- The scalar work along one generator, including its entire exterior tail. -/
theorem work_eq (ω : Angle) (hτ : 0 ≤ τ) :
    IntegrableOn (W ω) (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), W ω u) =
      m * f 0 (sky ω) - boundary T (weighted ψ F τ) ω := by
  let b := max (T (sky ω) - τ) 0
  have hb : 0 ≤ b := le_max_right _ _
  have hn : ∀ᵐ u ∂MeasureTheory.volume, u ≠ b := by simp [ae_iff]
  have ha : interior f ψ a F τ ω =ᵐ[MeasureTheory.volume.restrict (Ioc 0 b)] W ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hn] with u hu hu'
    have ht := lt_of_le_of_ne hu.2 hu'
    have hl := (lt_max_iff.mp ht).resolve_right hu.1.not_gt
    exact (r.inside ω u hu.1 (by linarith)).symm
  have hi : IntegrableOn (W ω) (Ioc 0 b) :=
    (((h.interior_cont w τ ω).mono (show Icc 0 b ⊆ Ici 0 from Icc_subset_Ici_self)
      ).integrableOn_Icc.mono_set Ioc_subset_Icc_self : Integrable _ _).congr ha
  have he : EqOn (fun u => a u (sky ω) * onGraph T f F ω) (W ω) (Ioi b) := by
    intro u hu
    obtain ⟨hp,hp'⟩ := max_lt_iff.mp hu
    exact (r.outside ω u hp' (by linarith)).symm
  have ho : IntegrableOn (W ω) (Ioi b) := IntegrableOn.congr_fun
    (((w.integrable ω).mono_set (Ioi_subset_Ioi hb)).mul_const (onGraph T f F ω)) he measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hb, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi ho,
    ← integral_congr_ae ha, ← intervalIntegral.integral_of_le hb,
    ← setIntegral_congr_fun measurableSet_Ioi he, integral_mul_const, w.tail ω b hb]
  refine ⟨hi.union ho, ?_⟩
  have hg : graphTerm T (weighted ψ F τ) ω = ψ b (sky ω) * graphTerm T F ω := by
    have hs (s : ℝ) (x : V3) : weighted ψ F τ s x = ψ (max (s-τ) 0) x • F s x := rfl
    simp only [graphTerm,hs,b,sky,smul_dotProduct,smul_eq_mul]
    ring
  unfold boundary onGraph
  rw [hg]
  have hq := h.finite_eq w ω hτ
  dsimp only at hq
  unfold b
  linarith

/-- Conservation with arbitrary time of restart. -/
theorem gauss (hτ : 0 ≤ τ) :
    (∀ ω, IntegrableOn (W ω) (Ioi 0)) ∧
    Integrable (fun ω => ∫ u in Ioi (0:ℝ), W ω u) skyProb ∧
    (∫ ω, (∫ u in Ioi (0:ℝ), W ω u) ∂skyProb) = m * ∫ ω, f 0 (sky ω) ∂skyProb := by
  have ht : ∀ s, 0 ≤ s → ∀ θ φ, s ≤ T (nVec θ φ) →
      weighted ψ F τ s (nVec θ φ) ⬝ᵥ nVec θ φ = 0 := by
    intro s hs θ φ hθ
    change (ψ (max (s-τ) 0) (nVec θ φ) • F s (nVec θ φ)) ⬝ᵥ nVec θ φ = 0
    rw [smul_dotProduct,show F s (nVec θ φ) ⬝ᵥ nVec θ φ = 0 from
      h.tangent s hs (θ,φ) hθ,smul_zero]
  have hb : Integrable (boundary T (weighted ψ F τ)) skyProb ∧
      (∫ ω, boundary T (weighted ψ F τ) ω ∂skyProb) = 0 :=
    stokes_graph (fun θ φ => w.domain (θ,φ)) (regular_weighted w.reg h.reg τ)
      h.time (fun θ φ => h.nonneg (θ,φ)) ht
  have hi : Continuous fun ω : Angle => f 0 (sky ω) :=
    h.cont.comp (continuous_const.prodMk continuous_nVec)
  have hf := (integrable_skyProb hi.continuousOn).const_mul m
  have he := funext fun ω => (h.work_eq w r ω hτ).2
  refine ⟨fun ω => (h.work_eq w r ω hτ).1,?_⟩
  rw [he,integral_sub hf hb.1,integral_const_mul,hb.2,sub_zero]
  exact ⟨hf.sub hb.1,rfl⟩

end Flux

end Maxwell

end RN


end

end NullPenrose.ShearedFit
