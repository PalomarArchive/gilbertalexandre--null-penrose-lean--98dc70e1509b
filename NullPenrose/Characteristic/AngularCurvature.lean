module

public import NullPenrose.Characteristic.AngularBrioschi

/-!
# The Cartan expression is angular

We isolate the dependence on a single two-metric and its angular
derivatives. In particular neither the choice of a radial extension
nor any of its derivatives enter the curvature.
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

namespace Surface

variable (q : V3 → Endo)

def density (x : V3) := Real.sqrt (Screen.det x (tangentPart x (q x)))

def cofactor (x : V3) :=
  let r := density q x
  let k := Real.sqrt (Screen.tr x (q x) + 2 * r)
  Tensor.adjugate x ((1 / k) • tangentPart x (q x + r • ContinuousLinearMap.id ℝ V3))

def flux (x : V3) :=
  Screen.flux x (cofactor q x) (density q x)
    (fun i => Screen.tr x ((fderiv ℝ (cofactor q) x).flip (Pi.single i 1)))

def K (θ φ : ℝ) := (1 - divS (flux q) θ φ) / density q (nVec θ φ)

lemma slice_flux (S : ScreenMetric) {s : ℝ} {x : V3}
    (hd : DifferentiableAt ℝ S.rawAdj (s,x)) :
    flux (fun y => S.q (s,y)) x = S.rawFlux (s,x) := by
  have he : fderiv ℝ (cofactor (fun y => S.q (s,y))) x =
      (fderiv ℝ S.rawAdj (s,x)).comp (ContinuousLinearMap.inr ℝ ℝ V3) :=
    ContinuousLinearMap.ext fun v => fderiv_slice hd v
  rw [flux, he]
  rfl

lemma flux_near (S : ScreenMetric) {s : ℝ} {x : V3} (hz : (s,x) ∈ tube S.T) :
    flux (fun y => S.q (s,y)) =ᶠ[𝓝 x] (fun y => S.rawFlux (s,y)) := by
  have h : Tendsto (fun y => (s,y)) (𝓝 x) (𝓝 (s,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [h.eventually (S.rawAdj_near hz).eventuallyEq_nhds] with y hy
  exact slice_flux S ((S.rootAdj_C2.differentiable (by norm_num) _).congr_of_eventuallyEq hy)

theorem cartan (S : ScreenMetric) {s θ φ : ℝ} (hs : s ∈ Icc 0 (S.T (nVec θ φ))) :
    K (fun y => S.q (s,y)) θ φ = S.intrinsicGauss s θ φ := by
  have hz : (s,nVec θ φ) ∈ tube S.T := ⟨nVec_dot_self _ _,hs⟩
  have hd := (S.rootFlux_C1.differentiable one_ne_zero _).congr_of_eventuallyEq (S.rawFlux_near hz)
  simp only [K,divS,(flux_near S hz).fderiv_eq,fderiv_slice hd,ScreenMetric.intrinsicGauss,jdiv]
  rfl

structure Positive : Prop where
  smooth : ContDiff ℝ 4 q
  symmetric : ∀ ω, (block (axes ω) (q (nVec ω.1 ω.2)))ᵀ = block (axes ω) (q (nVec ω.1 ω.2))
  det_pos : ∀ ω, 0 < (block (axes ω) (q (nVec ω.1 ω.2))).det
  tr_pos : ∀ ω, 0 < Matrix.trace (block (axes ω) (q (nVec ω.1 ω.2)))

namespace Positive

variable {q} (h : Positive q)
include h

lemma det {x : V3} (hx : x ∈ S2) : 0 < Screen.det x (tangentPart x (q x)) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [det_block (axes_frame (θ,φ))]
  exact h.det_pos _

lemma trace {x : V3} (hx : x ∈ S2) : 0 < Screen.tr x (q x) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [tr_block (axes_frame (θ,φ))]
  exact h.tr_pos _

lemma exists_volume :
    ∃ r : V3 → ℝ, ContDiff ℝ 4 r ∧ (∀ x, 0 < r x) ∧
      ∀ x ∈ S2, r x ^ 2 = Screen.det x (tangentPart x (q x)) := by
  have hn : S2.Nonempty := ⟨_,nVec_dot_self 0 0⟩
  have hd : ContDiff ℝ 4 (fun x => Screen.det x (tangentPart x (q x))) :=
    Screen.det_smooth contDiff_id (smooth_tangentPart contDiff_id h.smooth)
  obtain ⟨f,hf,hp,he⟩ := positive_near isCompact_S2 hn hd (fun _ hx => h.det hx)
  exact ⟨_, hf.sqrt (fun x => (hp x).ne'), fun x => Real.sqrt_pos.mpr (hp x),
    fun x hx => (Real.sq_sqrt (hp x).le).trans (he x hx).self_of_nhds⟩

lemma exists_scale {r : V3 → ℝ} (hr : ContDiff ℝ 4 r) (hp : ∀ x, 0 < r x) :
    ∃ k : V3 → ℝ, ContDiff ℝ 4 k ∧ (∀ x, 0 < k x) ∧
      ∀ x ∈ S2, k x ^ 2 = Screen.tr x (q x) + 2 * r x := by
  have hn : S2.Nonempty := ⟨_,nVec_dot_self 0 0⟩
  have hd : ContDiff ℝ 4 (fun x => Screen.tr x (q x) + 2 * r x) :=
    (Screen.tr_smooth contDiff_id h.smooth).add (contDiff_const.mul hr)
  obtain ⟨f,hf,hpos,he⟩ := positive_near isCompact_S2 hn hd
    (fun x hx => add_pos (h.trace hx) (mul_pos (by norm_num) (hp x)))
  exact ⟨_, hf.sqrt (fun x => (hpos x).ne'), fun x => Real.sqrt_pos.mpr (hpos x),
    fun x hx => (Real.sq_sqrt (hpos x).le).trans (he x hx).self_of_nhds⟩

end Positive
end Surface

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
