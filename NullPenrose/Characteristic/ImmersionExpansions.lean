module

public import NullPenrose.Characteristic.ImmersionEinstein

/-!
# Ambient second fundamental forms of the level spheres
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

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Immersion

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace Map4
variable (P : Map4 E) {y a b : Event}

lemma fixed_column (y : Event) (hb : b.2.2 = 0) :
    ∀ᶠ x in 𝓝 0, fderiv ℝ (localMap y) x b = b := by
  have hm : Tendsto (projectAt y) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (projectAt y).continuous.continuousAt (x := 0)
  filter_upwards [hm.eventually (Normal.near_disk Normal.zero_disk)] with x hx
  have ht : Tan y.2.2 b := by simp [Tan,hb]
  have hz : fderiv ℝ Normal.root (projectAt y x) b = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (Normal.root_pos (projectAt y x)).ne'
    rw [Normal.root_diff hx,inner,hb,dotProduct_zero,neg_zero]
  rw [local_diff,project_eq ht,Normal.J,hz,zero_smul,add_zero]

lemma mixed (ha : Tan y.2.2 a) (hb : b.2.2 = 0) :
    (P.chart y).H 0 a b = fderiv ℝ (fun q => P.D q b) y a := by
  have h : ContDiff ℝ 1 (fun q => P.D q b) :=
    (P.D_C6.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)).clm_apply contDiff_const
  have hd : HasDerivAt (fun t => localMap y (affineLine 0 a t)) a 0 := by
    simpa only [local_center ha] using
      derivative ((local_C3 y).of_le (by norm_num)) 0 a
  have hm := (h.differentiable one_ne_zero y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (by rw [affine_zero,local_zero])
  apply ((P.chart y).move 0 a b).unique
  apply hm.congr_of_eventuallyEq
  have hu : Tendsto (affineLine 0 a) (𝓝 0) (𝓝 0) := by
    simpa only [affine_zero] using (affine_deriv 0 a).continuousAt.tendsto
  filter_upwards [hu.eventually (fixed_column y hb)] with t ht
  rw [P.diff,ht]
  rfl

lemma horizon_column (b : Event) (z : Base) (u : V3) :
    fderiv ℝ (fun q => P.D (atH q) b) z (0,u) =
      fderiv ℝ (fun q => P.D q b) (atH z) (horizontal u) := by
  have h : ContDiff ℝ 1 (fun q => P.D q b) :=
    (P.D_C6.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)).clm_apply contDiff_const
  let L : Base →L[ℝ] Event :=
    (ContinuousLinearMap.fst ℝ ℝ V3).prod
      ((0 : Base →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ V3))
  change fderiv ℝ ((fun q => P.D q b) ∘ L) z (0,u) = _
  rw [fderiv_comp z (h.differentiable one_ne_zero _) (L.differentiable _),L.fderiv]
  rfl

theorem second_form (M : Ambient E) {z : Base} (hx : z.2 ∈ S2) {u : V3}
    (hu : u ⬝ᵥ z.2 = 0) (hb : b.2.2 = 0) :
    (P.pullback M).K (atH z) (horizontal u) b (horizontal u) =
      let q := P.D (atH z) (horizontal u)
      M.K (P.f (atH z)) q (P.D (atH z) b) q +
        M.g (P.f (atH z)) (fderiv ℝ (fun x => P.D (atH x) b) z (0,u)) q := by
  have h : Tan (atH z).2.2 (horizontal u) := hu
  dsimp only
  rw [P.koszul M hx h (show Tan z.2 b by simp [Tan,hb]) h,P.mixed h hb,P.horizon_column]

end Map4

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
