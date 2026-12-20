module

public import NullPenrose.ShearedComplete.MaxwellDivergence

/-!
# Closure and conservation for a boosted Maxwell two-form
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

namespace Gauge

open Observer

variable (O : Observer)

open NullPenrose.ShearedFit.RN.Maxwell.Field

variable (S : Physical)

/-- The radial scalar on the tilted affine sections. -/
def carried (p : Screen.Base → ℝ) (F : ℝ → V3 → V3) (z : Screen.Base) : ℝ :=
  let w := O.back z
  p w - w.1 / S.q w * (O.b w.2 ⬝ᵥ F w.1 w.2)

variable {p : Screen.Base → ℝ} {F : ℝ → V3 → V3}

theorem continuous_carried (hp : Continuous p) (hF : ContDiff ℝ 2 (uncurry F)) :
    Continuous (carried O S p F) := by
  have hb := O.back_C2.continuous
  exact (hp.comp hb).sub
    ((hb.fst.div (S.q_C2.continuous.comp hb) (fun _ => (S.q_pos _).ne')).mul
      ((O.b_C1.continuous.comp hb.snd).dotProduct (hF.continuous.comp hb)))

theorem density_eq (p : Screen.Base → ℝ) (F : ℝ → V3 → V3) (η : Angle) {s : ℝ}
    (hs : s ∈ Icc 0 ((O.physical S).X η).T) :
    let x := n (O.source η)
    let t := s / O.factor η
    density (O.physical S) (carried O S p F) s (n η) =
      O.factor η^2 * (density S p t x - t * (O.b x ⬝ᵥ F t x)) := by
  dsimp only [density,carried]
  rw [O.area_density S η hs,O.back_eq]
  have hq := S.q_pos (s/O.factor η,n (O.source η))
  dsimp only
  field_simp

theorem initial (hp : Continuous p) (hF : ContDiff ℝ 2 (uncurry F)) :
    (∫ η, density (O.physical S) (carried O S p F) 0 (sky η) ∂skyProb) =
      ∫ ω, density S p 0 (sky ω) ∂skyProb := by
  have hc : Continuous (density (O.physical S) (carried O S p F) 0) :=
    ((O.physical S).q_C2.continuous.mul (continuous_carried O S hp hF)).comp
      (continuous_const.prodMk continuous_id')
  refine O.change_variables hc (density S p 0) ?_
  intro η
  rw [density_eq O S p F η ⟨le_rfl,((O.physical S).X η).hT.le⟩]
  simp only [zero_div,zero_mul,sub_zero]
  have h := O.pos η
  field_simp

theorem ds_eq (hF : ContDiff ℝ 2 (uncurry F)) (t : ℝ) (x : V3) :
    HasDerivAt (fun u => F u x) (ds F t x) t := by
  have h := (hF.differentiable (by norm_num) (t,x)).hasFDerivAt.comp_hasDerivAt
    t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact h

theorem closed (hF : ContDiff ℝ 2 (uncurry F)) (h : Flux S.T (density S p) F)
    (η : Angle) (s : ℝ) (hs : 0 < s) (ht : s < (O.physical S).T (sky η)) :
    HasDerivAt (fun u => density (O.physical S) (carried O S p F) u (sky η))
      (divZS (pushed O F) s η) s := by
  let x := n (O.source η)
  let t := s / O.factor η
  have ht' : s < ((O.physical S).X η).T := by rw [(O.physical S).graph η]; exact ht
  have h₁ := O.interior S.toPolar η ⟨hs,ht'⟩
  have h₂ : t < S.T (sky (O.source η)) := by
    change t < S.T (nVec _ _)
    rw [← S.graph (O.source η)]
    exact h₁.2
  have hd := h.eqn (O.source η) t h₁.1 h₂
  have hf := hasDerivAt_dot (hasDerivAt_const t (O.b x)) (ds_eq hF t x)
  have he := ((hd.sub ((hasDerivAt_id' t).mul hf)).const_mul (O.factor η ^ 2)).comp s
    ((hasDerivAt_id' s).div_const (O.factor η))
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [divergence O hF s η (h.tangent t h₁.1.le _ h₂.le)]
    simp only [zero_dotProduct,zero_add,t,x,n]
    have hp := O.pos η
    field_simp
    ring
  · filter_upwards [Ioo_mem_nhds hs ht'] with u hu
    exact density_eq O S p F η (Ioo_subset_Icc_self hu)

end Gauge

end Maxwell

end RN


end

end NullPenrose.ShearedFit
