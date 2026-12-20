module

public import NullPenrose.Characteristic.CollarSheet

/-!
# Finite invariant Penrose bound from the metric

Energy and spatial momentum are respectively the monopole and dipole
of the measured graph aspect. In the equality statement all boosted
levels are actual graph cuts, with their pressure read by tracing the
normal acceleration, and their torsion corrected for the new affine
normalization.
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

open Boost

variable (F : Fields)

/-- Radius of the initial metric from its total area divided by four pi. -/
def areaRadius : ℝ := Real.sqrt (∫ ω, F.q (0, nVec ω.1 ω.2) ∂skyProb)

def boostCut (v : V3) (t s θ φ : ℝ) := cut v t (fac v t (nVec θ φ) * s)

lemma boostCut_eq (v : V3) (t s θ φ : ℝ) :
    boostCut v t s θ φ (nVec θ φ) = s := cut_recover _ _ _ _

def boostRadius (v : V3) (t s θ φ : ℝ) : ℝ :=
  fac v t (nVec θ φ) * F.cutRadius (boostCut v t s θ φ) (nVec θ φ)

def boostW (v : V3) (t s θ φ : ℝ) : V3 :=
  F.cutW (boostCut v t s θ φ) (nVec θ φ) - drift v t (nVec θ φ)

def boostP (v : V3) (t s θ φ : ℝ) : ℝ :=
  fac v t (nVec θ φ) * F.cutExpansion (boostCut v t s θ φ) θ φ

def boostDerivative (T : V3 → ℝ) (v : V3) (t : ℝ) (x e : V3) : E :=
  fderiv ℝ (cut v t 1) x e • ell +
    cut v t 1 x • F.conn (graphPoint T x) (cutDir T x e) ell

/-- Compute the torsion of the pair scaled by the reciprocal boost factor. -/
theorem boostW_metric {v : V3} (hv : v ⬝ᵥ v = 1) (t s θ φ : ℝ)
    {e : V3} (he : e ⬝ᵥ nVec θ φ = 0) :
    let x := nVec θ φ
    let T := boostCut v t s θ φ
    (-F.metric (atH (graphPoint T x)) (fac v t x • F.cutNormal T x)
      (F.boostDerivative T v t x e)) = F.boostW v t s θ φ ⬝ᵥ e := by
  dsimp only
  have h := fac_pos v t (nVec θ φ)
  rw [boostW, sub_dotProduct, ← F.cutW_eq, boostDerivative, F.metric_smul, F.metric_symm,
    F.metric_add, F.metric_smul, F.metric_smul, F.metric_symm _ ell,
    (F.cutNormal_null _ _).2.1, F.metric_symm _ (F.conn _ _ _), ← tgrad_dot_tan he,
    grad_cut hv _ _ (nVec_unit _ _), smul_dotProduct, smul_eq_mul, cut]
  field_simp
  ring

lemma boostRadius_eq (v : V3) (t s θ φ : ℝ) :
    F.boostRadius v t s θ φ = fac v t (nVec θ φ) * F.r (s, nVec θ φ) := by
  rw [boostRadius, cutRadius, graphPoint, boostCut_eq]

def Schwarzschild (ν : ℝ) (T : V3 → ℝ) (v : V3) (t : ℝ) : Prop :=
  ∀ θ φ, F.expansion other 0 θ φ = 0 ∧ ∀ s ∈ Icc 0 (T (nVec θ φ)),
    let R := F.boostRadius v t s θ φ
    R = fac v t (nVec θ φ) * s + F.areaRadius ∧
    F.boostW v t s θ φ = 0 ∧ F.EinsteinLN s θ φ + 3 * ν = 0 ∧
    F.boostP v t s θ φ = -(1 - 2 * FiniteInequality.mν ν F.areaRadius / R + ν * R ^ 2) / R

namespace Physical

variable {F} {ν : ℝ} {T : V3 → ℝ} (H : F.Physical ν T)
include H

lemma rate (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (T (nVec θ φ))) :
    F.rho (s, nVec θ φ) = 1 / F.r (s, nVec θ φ) := by
  change H.sheet.rate s (nVec θ φ) = 1 / H.sheet.r s θ φ
  rw [H.sheet.rate_eq_inv H.admissible.noNull θ φ hs,
    H.sheet.r_eq_add H.admissible.noNull θ φ hs, one_div]

lemma restW (v : V3) (t θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (T (nVec θ φ))) :
    F.boostW v t s θ φ = H.sheet.restW v t s θ φ := by
  rw [boostW, cutW, graphPoint, boostCut_eq, H.rate θ φ hs]
  rfl

lemma restP (v : V3) (t θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (T (nVec θ φ))) :
    F.boostP v t s θ φ = H.sheet.restP v t s θ φ := by
  have h : ContDiff ℝ 2 (boostCut v t s θ φ) := cut_C2 _ _ _
  rw [boostP, F.cutExpansion_eq h, graphPoint, boostCut_eq, H.rate θ φ hs,
    SmoothBalanceSheet.restP, H.pressure, dotProduct_comm (tgrad _ _), one_div, inv_mul_eq_div]
  rfl

lemma schwarzschild_iff (v : V3) (t : ℝ) :
    F.Schwarzschild ν T v t ↔ H.sheet.SchwarzschildFrame v t := by
  unfold Schwarzschild SmoothBalanceSheet.SchwarzschildFrame
  apply forall_congr'
  intro θ
  apply forall_congr'
  intro φ
  rw [F.expansion_other]
  refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun hs => ?_
  dsimp only
  rw [H.restW v t θ φ hs, H.restP v t θ φ hs, F.boostRadius_eq, ← F.energy_eq]
  rfl

/-- Positive mass lower bound with the observed dipole in the same frame. -/
theorem penrose (hν : 0 ≤ ν) :
    Real.sqrt (‖SkyMomentum.dipole (F.cutAspect ν H.smooth)‖ ^ 2 +
      FiniteInequality.mν ν F.areaRadius ^ 2) ≤ SkyMomentum.energy (F.cutAspect ν H.smooth) := by
  rw [← H.observation]
  exact H.sheet.thm_finite H.admissible hν

/-- Equality determines all constrained null data in a single boosted frame. -/
theorem rigidity (hν : 0 ≤ ν) :
    SkyMomentum.energy (F.cutAspect ν H.smooth) =
      Real.sqrt (‖SkyMomentum.dipole (F.cutAspect ν H.smooth)‖ ^ 2 +
        FiniteInequality.mν ν F.areaRadius ^ 2) ↔
      ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ F.Schwarzschild ν T v t := by
  rw [← H.observation]
  refine (H.sheet.thm_finite_schwarzschild H.admissible hν).trans ?_
  exact exists_congr fun v => exists_congr fun t => and_congr_right fun _ =>
    (H.schwarzschild_iff v t).symm

end Physical
end Fields

end Collar

end

end NullPenrose.Characteristic
