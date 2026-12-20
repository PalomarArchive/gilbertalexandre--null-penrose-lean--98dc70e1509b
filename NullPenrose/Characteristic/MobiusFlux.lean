module

public import NullPenrose.Characteristic.MobiusPressure

/-!
# Scalar flux and conformal weight of the mass aspect

Covariance holds for every value of the connection coefficient and
cosmological term. No energy condition or field equation is needed.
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

namespace Affine

namespace Mobius

lemma Δ_congr {p q : V3 → ℝ} (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (he : EqOn p q S2) {x : V3} (hx : x ∈ S2) : Δ p x = Δ q x := by
  have hg (θ φ : ℝ) : tgrad p (nVec θ φ) = tgrad q (nVec θ φ) := by
    have hv := nVec_dot_self θ φ
    exact ext_tangent hv (tgrad_tan p _ hv) (tgrad_tan q _ hv) (fun a ha => by
      rw [tgrad_dot_tan ha,tgrad_dot_tan ha]
      exact diff_on_sphere (hp.differentiable (by norm_num) _) (hq.differentiable (by norm_num) _)
        he hv ha)
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [Δ,Δ,← divS_eq_divA,← divS_eq_divA,divS_congr_S2 (contDiff_tgrad hp)
    (contDiff_tgrad hq) hg]

lemma Δ_add {p q : V3 → ℝ} (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    {x : V3} (hx : x ∈ S2) : Δ (fun y => p y + q y) x = Δ p x + Δ q x := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [Δ,Δ,Δ,tgrad_add (hp.of_le (by norm_num)) (hq.of_le (by norm_num)),
    ← divS_eq_divA,← divS_eq_divA,← divS_eq_divA,divS_add (contDiff_tgrad hp)
      (contDiff_tgrad hq)]

namespace Relates

variable {G : Geometry} {A B : Sky G} {C : Conformal}
    (h : Relates A B C.f) {x : V3} (hx : x ∈ S2)
include h hx

lemma log_transform :
    Δ (fun y => log (B.R y)) x =
      1 - C.k x ^ 2 + C.k x ^ 2 * Δ (fun y => log (A.R y)) (C.f x) := by
  let l := fun y => log (A.R y)
  let p := fun y => log (C.k y)
  have hl : ContDiff ℝ 2 l := A.log_R.of_le (by norm_num)
  have hp : ContDiff ℝ 2 p := C.log_C5.of_le (by norm_num)
  have hq := hl.comp (C.smooth.of_le (by norm_num))
  have he : EqOn (fun y => log (B.R y)) (fun y => p y + (l ∘ C.f) y) S2 := by
    intro y hy
    dsimp only
    rw [h.radius hy,Real.log_mul (C.pos y).ne' (A.R_pos _).ne']
    rfl
  have hk : Δ p x = 1 - C.k x ^ 2 := C.liouville hx
  have hg : Δ (l ∘ C.f) x = C.k x ^ 2 * Δ l (C.f x) := (C.gradient hl).trace hx
  rw [Δ_congr (B.log_R.of_le (by norm_num)) (hp.add hq) he hx,Δ_add hp hq hx,hk,hg]

lemma gauss : B.gaussAt x = A.gaussAt (C.f x) := by
  rw [Sky.gaussAt,Sky.gaussAt,h.radius hx,h.log_transform hx]
  field_simp [(C.pos _).ne',(A.R_pos _).ne']
  ring

theorem flux (τ : ℝ) : B.fluxAt τ x = A.fluxAt τ (C.f x) := by
  have hd : divA B.Z x = C.k x ^ 2 * divA A.Z (C.f x) := h.pulls.trace hx
  rw [Sky.fluxAt,Sky.fluxAt,h.gauss hx,h.pressure hx,h.radius hx,hd,h.pulls.square hx]
  field_simp [(C.pos _).ne',(A.R_pos _).ne']

theorem aspect (τ ν : ℝ) : B.aspectAt τ ν x = C.k x ^ 3 * A.aspectAt τ ν (C.f x) := by
  rw [Sky.aspectAt,Sky.aspectAt,h.flux hx,h.radius hx,mul_pow,mul_assoc]

omit hx in
theorem polar (τ ν θ φ a b : ℝ)
    (hx : nVec θ φ = x) (hy : nVec a b = C.f x) :
    B.aspect τ ν θ φ = C.k x ^ 3 * A.aspect τ ν a b := by
  rw [← A.aspect_polar,← B.aspect_polar,hx,hy]
  exact h.aspect (hx ▸ nVec_dot_self _ _) τ ν

end Relates

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
