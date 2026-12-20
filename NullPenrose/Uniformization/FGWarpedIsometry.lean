module

public import NullPenrose.Uniformization.FGWarpedTransition
public import NullPenrose.Uniformization.FGAdSLimit


/-!
# The actual overlap metric on a spherical end

The coordinate identity for the retarded time and areal radius is
differentiated before evaluating the Gaussian metric. This proves the
isometry for all tangent vectors on an open spacetime neighborhood.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd.Warped


open Static

namespace Mass
variable {P : Mass} {U : Solution P.γ P.β} {z : ℝ}

namespace Transition

variable (T : P.Transition U z)

def chart : Change where
  f y := ((T.f (base y)).1,(T.f (base y)).2,y.2.2)
  regular := by
    have h : ContDiff ℝ 2 base := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hf := T.regular.comp h
    exact hf.fst.prodMk (hf.snd.prodMk (contDiff_snd.comp contDiff_snd))

lemma differential (y a : Cyl) :
    base (T.chart.D y a) = fderiv ℝ T.f (base y) (base a) ∧
    (T.chart.D y a).2.2 = a.2.2 := by
  have hd := Gaussian.derivative (T.chart.regular.of_le (by norm_num)) y a
  have hf := (T.regular.differentiable (by norm_num) (base y)).hasFDerivAt
  have hh := hf.comp_hasDerivAt_of_eq 0 (base_deriv y a) (by rw [affine_zero])
  let R : Event →L[ℝ] Pair :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × V3)).prod
      ((ContinuousLinearMap.fst ℝ ℝ V3).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V3)))
  let V : Event →L[ℝ] V3 :=
    (ContinuousLinearMap.snd ℝ ℝ V3).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V3))
  have hv := V.hasFDerivAt.comp_hasDerivAt 0 (Gaussian.affine_deriv y a)
  exact ⟨(R.hasFDerivAt.comp_hasDerivAt 0 hd).unique hh,
    (V.hasFDerivAt.comp_hasDerivAt 0 hd).unique hv⟩

lemma derivatives {y : Cyl} (hy : P.Exterior U y.1)
    (he : P.forward ∘ T.f =ᶠ[𝓝 (base y)] P.retarded U) (a : Cyl) :
    fderiv ℝ P.forward (base (T.chart.f y)) (base (T.chart.D y a)) =
      (-P.L * U.D y.1 / y.1^2 * a.1,P.L*((U.D y.1)⁻¹*a.1-a.2.1)) := by
  rw [(T.differential y a).1]
  have hf := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (P.forward_smooth.differentiable (by simp) _)
    (T.regular.differentiable (by norm_num) _)] at hf
  exact (congrArg (fun L : Pair →L[ℝ] Pair => L (base a)) hf).trans
    (P.retarded_d U (p := base y) hy (base a))

lemma du {y : Cyl} (hy : P.Exterior U y.1)
    (he : P.forward ∘ T.f =ᶠ[𝓝 (base y)] P.retarded U) (a : Cyl) :
    (T.chart.D y a).2.1 = P.L*((U.D y.1)⁻¹*a.1-a.2.1) := by
  have hd := congrArg Prod.snd (T.derivatives hy he a)
  rw [P.forward_d] at hd
  exact hd

lemma angular {y : Cyl} {b : Cyl} (hb : Tan y.2.2 b) (a : Cyl) :
    hpair (T.chart.f y) (T.chart.D y a) (T.chart.D y b) = a.2.2 ⬝ᵥ b.2.2 := by
  simp only [hpair,Gaussian.inner,(T.differential y a).2,(T.differential y b).2,
    show (T.chart.f y).2.2 = y.2.2 from rfl]
  rw [dotProduct_comm y.2.2 b.2.2,show b.2.2 ⬝ᵥ y.2.2 = 0 from hb,mul_zero,sub_zero]

lemma metric {y : Cyl} (hy : P.Exterior U y.1) (hx : y.2.2 ∈ S2)
    (he : P.forward ∘ T.f =ᶠ[𝓝 (base y)] P.retarded U) {b : Cyl} (hb : Tan y.2.2 b) (a : Cyl) :
    (U.data P.length).physical y a b = P.source.M.g (T.chart.f y) (T.chart.D y a) (T.chart.D y b) := by
  have hr : P.radius (base (T.chart.f y)) = U.radius P.L y.1 :=
    congrArg Prod.fst he.self_of_nhds
  have hm : (U.data P.length).physical y a b = _ := hy.metric y.2.1 _ hx a b hb
  rw [P.ef_metric]
  rw [hm,T.derivatives hy he a,T.derivatives hy he b,T.du hy he a,T.du hy he b,
    T.angular hb a,hr,hy.potential,hy.radial.deriv]
  have hz := hy.positive
  have hd := hy.lapse
  field_simp
  ring

lemma isometry (h : ∀ᶠ t in 𝓝 z, P.Exterior U t) (x : V3) :
    T.chart.Isometry (U.data P.length) P.source.M (z,U.time z,x) := by
  have h₁ : ContinuousAt (fun y : Cyl => y.1) (z,U.time z,x) :=
    continuous_fst.continuousAt
  have h₂ : ContinuousAt base (z,U.time z,x) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have he : P.forward ∘ T.f =ᶠ[𝓝 (base (z,U.time z,x))] P.retarded U := T.equation
  filter_upwards [h₁.eventually h,h₂.eventually he.eventually_nhds] with y hy he
  intro hx
  exact ⟨hx,fun a _ _ hb => T.metric hy hx he hb a⟩

end Transition
end Mass
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
