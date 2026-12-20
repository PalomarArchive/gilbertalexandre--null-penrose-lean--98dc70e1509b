module

public import NullPenrose.Characteristic.GaussianPenrose

/-!
# Integrating a conserved flux through angular graphs

Divergence of the integrated current includes the moving endpoint.
After integration on the sphere the graph flux is exactly the
initial flux. No angular invariance of the graph is used.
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

namespace EM

open NullPenrose.SkyTransport NullPenrose.ShearedComplete

def terminal (T : V3 → ℝ) (ρ : Base → ℝ) (J : Base → V3) (x : V3) :=
  ρ (T x,x) + fderiv ℝ T x (J (T x,x))

theorem terminal_balance {T : V3 → ℝ} (hT : ContDiff ℝ 1 T) (hp : ∀ x ∈ S2, 0 ≤ T x)
    {ρ : Base → ℝ} (hr : Continuous ρ) {J : Base → V3} (hJ : ContDiff ℝ 1 J)
    (ht : ∀ z ∈ tube T, J z ⬝ᵥ z.2 = 0)
    (hd : ∀ θ φ, ∀ s ∈ Ioo 0 (T (nVec θ φ)),
      HasDerivAt (fun t => ρ (t,nVec θ φ)) (jdiv J s θ φ) s)
    (θ φ : ℝ) :
    let x := nVec θ φ
    terminal T ρ J x = ρ (0,x) + divS (Moving.primitive J T) θ φ := by
  have hx := nVec_dot_self θ φ
  have hc : Continuous (fun t => ρ (t,nVec θ φ)) := hr.comp (continuous_id.prodMk continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hp _ hx)
    hc.continuousOn (hd θ φ) (((continuous_jdiv hJ).slice θ φ).intervalIntegrable _ _)
  have hh := ht _ (show (T (nVec θ φ),nVec θ φ) ∈ tube T from ⟨hx,hp _ hx,le_rfl⟩)
  dsimp only
  rw [terminal,Moving.divergence hJ hT,he,tgrad_dot_tan hh]
  ring

theorem terminal_mean {T : V3 → ℝ} (hT : ContDiff ℝ 1 T) (hp : ∀ x ∈ S2, 0 ≤ T x)
    {ρ : Base → ℝ} (hr : Continuous ρ) {J : Base → V3} (hJ : ContDiff ℝ 1 J)
    (ht : ∀ z ∈ tube T, J z ⬝ᵥ z.2 = 0)
    (hd : ∀ θ φ, ∀ s ∈ Ioo 0 (T (nVec θ φ)),
      HasDerivAt (fun t => ρ (t,nVec θ φ)) (jdiv J s θ φ) s) :
    (∫ ω : ℝ × ℝ, terminal T ρ J (nVec ω.1 ω.2) ∂skyProb) =
      ∫ ω : ℝ × ℝ, ρ (0,nVec ω.1 ω.2) ∂skyProb := by
  have hf := Moving.smooth hJ hT
  have hv := integral_divS_skyProb hf (fun x hx =>
    Moving.tangent hJ (hp x hx) (fun s hs => ht _ ⟨hx,hs⟩))
  have hi : Integrable (fun ω : ℝ × ℝ => ρ (0,nVec ω.1 ω.2)) skyProb :=
    integrable_skyProb (hr.comp (continuous_const.prodMk continuous_nVec)).continuousOn
  have hj := integrable_skyProb (continuous_divS hf).continuousOn
  simp_rw [terminal_balance hT hp hr hJ ht hd]
  rw [integral_add hi hj,hv,add_zero]

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
