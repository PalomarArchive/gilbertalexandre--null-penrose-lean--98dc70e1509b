module

public import NullPenrose.ShearedComplete.RNCharge

public import NullPenrose.ShearedComplete.MaxwellStokes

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

/-- The incoming radial and angular densities of a closed two-form. -/
structure Flux (T : V3 → ℝ) (f : ℝ → V3 → ℝ) (F : ℝ → V3 → V3) : Prop where
  time : ContDiff ℝ 1 T
  nonneg : ∀ ω, 0 ≤ T (sky ω)
  cont : Continuous (uncurry f)
  reg : Regular univ F
  tangent : ∀ s, 0 ≤ s → ∀ ω, s ≤ T (sky ω) → F s (sky ω) ⬝ᵥ sky ω = 0
  eqn : ∀ ω s, 0 < s → s < T (sky ω) →
    HasDerivAt (fun t => f t (sky ω)) (divZS F s ω) s

/-- A weight whose radial derivative integrates to the remaining voltage. -/
structure Weight (U : Set V3) (ψ a : ℝ → V3 → ℝ) (m : ℝ) : Prop where
  domain : ∀ ω, U ∈ 𝓝 (sky ω)
  reg : Regular U ψ
  start : ∀ x ∈ U, ψ 0 x = -m
  deriv : ∀ ω u, 0 < u → HasDerivAt (fun t => ψ t (sky ω)) (a u (sky ω)) u
  cont : ∀ ω, ContinuousOn (fun t => a t (sky ω)) (Ici 0)
  integrable : ∀ ω, IntegrableOn (fun t => a t (sky ω)) (Ioi 0)
  tail : ∀ ω u, 0 ≤ u → (∫ s in Ioi u, a s (sky ω)) = -ψ u (sky ω)

variable {T : V3 → ℝ} {f ψ a : ℝ → V3 → ℝ} {F : ℝ → V3 → V3} {U : Set V3} {m τ : ℝ}

/-- Restart the weight from its constant initial value at time τ. -/
def weighted (ψ : ℝ → V3 → ℝ) (F : ℝ → V3 → V3) (τ s : ℝ) :=
  ψ (max (s-τ) 0) • F s

theorem regular_weighted (h : Regular U ψ) (k : Regular univ F) (τ : ℝ) :
    Regular U (weighted ψ F τ) := by
  let p (x : V3 × ℝ) := (x.1, max (x.2-τ) 0)
  have hp : Continuous p := by unfold p; fun_prop
  have hm : MapsTo p (U ×ˢ (univ : Set ℝ)) (U ×ˢ univ) := fun x hx => ⟨hx.1,trivial⟩
  have hu : U ×ˢ (univ : Set ℝ) ⊆ univ ×ˢ univ := Set.subset_univ _ |>.trans (by simp)
  have hc := h.continuous.comp hp.continuousOn hm
  refine ⟨hc.smul (k.continuous.mono hu), fun t x hx =>
    (h.diff _ _ hx).smul (k.diff t x trivial), continuousOn_clm_apply.mpr fun v => ?_⟩
  have hd := h.derivative.comp hp.continuousOn hm
  have hv : ContinuousOn (fun _ : V3 × ℝ => v) (U ×ˢ univ) := continuousOn_const
  refine ((hc.smul ((k.derivative.mono hu).clm_apply hv)).add
    ((hd.clm_apply hv).smul (k.continuous.mono hu))).congr ?_
  intro x hx
  simp only [weighted,fderiv_smul (h.diff _ _ hx.1) (k.diff _ _ trivial),
    add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rfl

theorem div_continuous (h : Regular U F) (ω : Angle) (hx : sky ω ∈ U) :
    Continuous fun s => divZS F s ω :=
  (((h.dslice hx).clm_apply continuous_const).dotProduct continuous_const).add
    (((h.dslice hx).clm_apply continuous_const).dotProduct continuous_const)

def angular (ψ : V3 → ℝ) (v : V3) (ω : Angle) :=
  fderiv ℝ ψ (sky ω) (eθ ω.1 ω.2) * (v ⬝ᵥ eθ ω.1 ω.2) +
  fderiv ℝ ψ (sky ω) (eφ ω.1 ω.2) * (v ⬝ᵥ eφ ω.1 ω.2)

theorem div_weighted (h : Regular U ψ) (k : Regular univ F) (τ s : ℝ) (ω : Angle)
    (hx : sky ω ∈ U) :
    divZS (weighted ψ F τ) s ω = ψ (max (s-τ) 0) (sky ω) * divZS F s ω +
      angular (ψ (max (s-τ) 0)) (F s (sky ω)) ω := by
  simp only [divZS,divD,weighted,angular,← show sky ω = nVec ω.1 ω.2 from rfl,
    fderiv_smul (h.diff _ _ hx) (k.diff _ _ trivial),add_apply,
    ContinuousLinearMap.smulRight_apply,smul_apply,
    add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

def interior (f ψ a : ℝ → V3 → ℝ) (F : ℝ → V3 → V3) (τ : ℝ) (ω : Angle) (u : ℝ) :=
  a u (sky ω) * f (τ+u) (sky ω) - angular (ψ u) (F (τ+u) (sky ω)) ω

namespace Flux

variable (h : Flux T f F) (w : Weight U ψ a m)
include h

theorem slice (ω : Angle) : Continuous (fun s => f s (sky ω)) :=
  h.cont.comp (continuous_id.prodMk continuous_const)

include w

theorem before (ω : Angle) {b : ℝ} (hb : 0 ≤ b) (hbτ : b ≤ τ) (ht : b ≤ T (sky ω)) :
    (∫ s in (0:ℝ)..b, divZS (weighted ψ F τ) s ω) =
      -m * f b (sky ω) - -m * f 0 (sky ω) := by
  have hx := mem_of_mem_nhds (w.domain ω)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    (continuous_const.mul (h.slice ω)).continuousOn (fun s hs => ?_)
    ((div_continuous (regular_weighted w.reg h.reg τ) ω hx).intervalIntegrable _ _)
  have hz : ψ 0 =ᶠ[𝓝 (sky ω)] fun _ => -m :=
    eventually_of_mem (w.domain ω) fun x h₁ => w.start x h₁
  rw [div_weighted w.reg h.reg τ s ω hx, max_eq_right (sub_nonpos.mpr (hs.2.le.trans hbτ)),
    w.start _ hx]
  have ha : angular (ψ 0) (F s (sky ω)) ω = 0 := by
    simp only [angular,hz.fderiv_eq (𝕜 := ℝ), fderiv_const_apply,zero_apply,zero_mul,add_zero]
  rw [ha,add_zero]
  exact (h.eqn ω s hs.1 (hs.2.trans_le ht)).const_mul _

theorem interior_cont (τ : ℝ) (ω : Angle) :
    ContinuousOn (interior f ψ a F τ ω) (Ici 0) := by
  have hx := mem_of_mem_nhds (w.domain ω)
  have hp : Continuous (fun u : ℝ => τ + u) := continuous_const.add continuous_id
  have hd := w.reg.dslice hx
  have hf := (h.reg.slice (x := sky ω) trivial).comp hp
  refine ((w.cont ω).mul (((h.slice ω).comp hp).continuousOn)).sub (Continuous.continuousOn ?_)
  exact ((hd.clm_apply continuous_const).mul (hf.dotProduct continuous_const)).add
    ((hd.clm_apply continuous_const).mul (hf.dotProduct continuous_const))

theorem after (ω : Angle) (hτ : 0 ≤ τ) {b : ℝ} (hb : 0 ≤ b)
    (ht : τ+b ≤ T (sky ω)) :
    (∫ u in (0:ℝ)..b, interior f ψ a F τ ω u) +
      (∫ s in τ..τ+b, divZS (weighted ψ F τ) s ω) =
      ψ b (sky ω) * f (τ+b) (sky ω) - -m * f τ (sky ω) := by
  have hx := mem_of_mem_nhds (w.domain ω)
  have hp : Continuous (fun u : ℝ => τ + u) := continuous_const.add continuous_id
  have hi := div_continuous (regular_weighted w.reg h.reg τ) ω hx
  have hiw := (h.interior_cont w τ ω).mono (show Icc (0:ℝ) b ⊆ Ici 0 from Icc_subset_Ici_self)
  have he : (∫ u in (0:ℝ)..b, interior f ψ a F τ ω u +
      divZS (weighted ψ F τ) (τ+u) ω) =
      ψ b (sky ω) * f (τ+b) (sky ω) - ψ 0 (sky ω) * f (τ+0) (sky ω) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
      ((w.reg.slice hx).mul ((h.slice ω).comp hp)).continuousOn (fun u hu => ?_)
      ((hiw.add (hi.comp hp).continuousOn).intervalIntegrable_of_Icc hb)
    have he := h.eqn ω (τ+u) (by linarith [hu.1]) ((add_lt_add_right hu.2 τ).trans_le ht)
    have hg := (w.deriv ω u hu.1).mul (he.comp u ((hasDerivAt_id' u).const_add τ))
    rw [div_weighted w.reg h.reg τ (τ+u) ω hx,add_sub_cancel_left,max_eq_left hu.1.le]
    unfold interior
    convert hg using 1
    simp only [Function.comp_apply,mul_one]
    ring
  have hi' : Continuous fun u => divZS (weighted ψ F τ) (τ+u) ω := hi.comp hp
  rw [intervalIntegral.integral_add (hiw.intervalIntegrable_of_Icc hb)
      (hi'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_left (fun s => divZS (weighted ψ F τ) s ω),
    w.start _ hx,add_zero] at he
  exact he

theorem finite_eq (ω : Angle) (hτ : 0 ≤ τ) :
    let b := max (T (sky ω) - τ) 0
    (∫ u in (0:ℝ)..b, interior f ψ a F τ ω u) + (∫ s in (0:ℝ)..T (sky ω),
      divZS (weighted ψ F τ) s ω) = ψ b (sky ω) * f (T (sky ω)) (sky ω) + m * f 0 (sky ω) := by
  dsimp only
  have hx := mem_of_mem_nhds (w.domain ω)
  rcases le_total (T (sky ω)) τ with ht | ht
  · rw [max_eq_right (sub_nonpos.mpr ht),w.start _ hx,
      h.before w ω (h.nonneg ω) ht le_rfl,intervalIntegral.integral_same]
    ring
  have hi := div_continuous (regular_weighted w.reg h.reg τ) ω hx
  have h₁ := h.before w ω hτ le_rfl ht
  have h₂ := h.after w ω hτ (sub_nonneg.mpr ht) (by linarith)
  rw [add_sub_cancel] at h₂
  rw [max_eq_left (sub_nonneg.mpr ht),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 τ)
      (hi.intervalIntegrable τ (T (sky ω))), h₁]
  linarith

end Flux

end Maxwell

end RN


end

end NullPenrose.ShearedFit
