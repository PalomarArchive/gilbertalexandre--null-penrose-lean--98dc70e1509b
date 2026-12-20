module

public import NullPenrose.Characteristic.CollarGraph

/-!
# Intrinsic observation on a moving cut

The induced metric is read independently of the ambient normal acceleration.
A direct product with a flat null plane realizes its intrinsic Levi-Civita
connection and Gaussian curvature. The resulting observation has no implicit
source primitive or integral of a field on the intervening levels.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

namespace Fields

variable (F : Fields)

def cutLog (T : V3 → ℝ) (x : V3) : ℝ := F.L (graphPoint T x)

def cutRadius (T : V3 → ℝ) (x : V3) : ℝ := F.r (graphPoint T x)

lemma cutLog_C2 {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) :
    ContDiff ℝ 2 (F.cutLog T) := F.hL.comp (hT.prodMk contDiff_id)

lemma cutRadius_C2 {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) :
    ContDiff ℝ 2 (F.cutRadius T) := F.r_C2.comp (hT.prodMk contDiff_id)

/-- Direct product of the induced metric and a flat null plane. -/
def onCut {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) : Fields where
  L z := F.cutLog T z.2
  W _ := 0
  p _ := 0
  hL := (F.cutLog_C2 hT).comp contDiff_snd
  hW := contDiff_const
  hp := contDiff_const
  tangent := by simp

lemma onCut_metric {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) (x e f : V3) :
    (F.onCut hT).metric (atH (0, x)) (horizontal e) (horizontal f) =
    F.metric (atH (graphPoint T x)) (cutDir T x e) (cutDir T x f) := by
  rw [F.induced_metric, screen_metric]
  rfl

lemma onCut_rho {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) (s : ℝ) (x : V3) :
    (F.onCut hT).rho (s, x) = 0 := by
  have h := hasDerivAt_ds ((F.onCut hT).hL1.differentiable one_ne_zero) s x
  exact h.unique (hasDerivAt_const s (F.cutLog T x))

/-- The screen in the product is totally geodesic, so its curvature
is the tangential curvature of the product. -/
lemma onCut_geodesic {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) (x e f : V3) :
    let a := (F.onCut hT).conn (0, x) (horizontal e) (horizontal f)
    a.1 = 0 ∧ a.2.1 = 0 := by
  simp only [conn_screen, onCut_rho, piN]
  simp [onCut]

/-- Contract the curvature on the two tangent planes of the product. -/
def cutGauss {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) (θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  let G := F.onCut hT
  let B (e f : V3) := (G.curv (0, x) (horizontal f) (horizontal e) (horizontal e)).2.2 ⬝ᵥ f
  (B (eθ θ φ) (eφ θ φ) + B (eφ θ φ) (eθ θ φ)) / (2 * G.q (0, x))

theorem cutGauss_eq {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) (θ φ : ℝ) :
    F.cutGauss hT θ φ = (1 - lapS (F.cutLog T) θ φ) / F.cutRadius T (nVec θ φ) ^ 2 := by
  dsimp only [cutGauss]
  rw [(F.onCut hT).screen_trace, F.onCut_rho, mul_zero, zero_mul, add_zero,
    jdiv_slice (F.onCut hT).U_C1, ← (F.onCut hT).U_slice, lapS_div (F.cutLog_C2 hT)]
  change 2 * (1 - divS (tgrad (F.cutLog T)) θ φ) /
    (2 * F.cutRadius T (nVec θ φ) ^ 2) = _
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- Torsion in the normal gauge whose outgoing generator is scaled by the cut radius. -/
def cutZ (T : V3 → ℝ) (x : V3) : V3 := F.cutW T x + tgrad (F.cutLog T) x

lemma cutZ_C1 {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) : ContDiff ℝ 1 (F.cutZ T) :=
  let h : ContDiff ℝ 1 (graphPoint T) := (hT.of_le (by norm_num)).prodMk contDiff_id
  ((F.hW1.comp h).sub ((F.rho_C1.comp h).smul (contDiff_tgrad hT))).add
    (contDiff_tgrad (F.cutLog_C2 hT))

lemma cutZ_tangent (T : V3 → ℝ) {x : V3} (hx : x ⬝ᵥ x = 1) :
    F.cutZ T x ⬝ᵥ x = 0 := by
  simp [cutZ, cutW, add_dotProduct, sub_dotProduct, smul_dotProduct,
    tgrad_tan _ _ hx]
  exact F.tangent (graphPoint T x) hx

/-- Twice the mass aspect of the cut, computed in this sky. -/
def cutAspect (ν : ℝ) {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) (θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  let R := F.cutRadius T x
  let Z := F.cutZ T
  R ^ 3 * F.cutGauss hT θ φ + R ^ 2 * F.cutExpansion T θ φ +
    R * divS Z θ φ + R * (Z x ⬝ᵥ Z x) / 3 + ν * R ^ 3

def scaledDerivative (T : V3 → ℝ) (x e : V3) : E :=
  fderiv ℝ (F.cutRadius T) x e • ell +
    F.cutRadius T x • F.conn (graphPoint T x) (cutDir T x e) ell

lemma scaledConnection {T : V3 → ℝ} (hT : ContDiff ℝ 2 T)
    {x e : V3} (he : e ⬝ᵥ x = 0) :
    (-F.metric (atH (graphPoint T x)) ((1 / F.cutRadius T x) • F.cutNormal T x)
      (F.scaledDerivative T x e)) = F.cutZ T x ⬝ᵥ e := by
  have hr : 0 < F.cutRadius T x := F.r_pos _
  have hd : fderiv ℝ (F.cutRadius T) x e =
      F.cutRadius T x * (tgrad (F.cutLog T) x ⬝ᵥ e) := by
    rw [← smul_eq_mul, ← smul_dotProduct]
    change _ = (fun y => exp (F.cutLog T y) • tgrad (F.cutLog T) y) x ⬝ᵥ e
    rw [← tgrad_exp ((F.cutLog_C2 hT).of_le (by norm_num)), tgrad_dot_tan he]
    rfl
  rw [cutZ, add_dotProduct, ← F.cutW_eq, scaledDerivative, F.metric_smul, F.metric_symm,
    F.metric_add, F.metric_smul, F.metric_smul, F.metric_symm _ ell,
    (F.cutNormal_null T x).2.1, F.metric_symm _ (F.conn _ _ _), hd]
  field_simp
  ring

end Fields

end Collar

end

end NullPenrose.Characteristic
