module

public import NullPenrose.Characteristic.ShearedGraph

/-!
# Polar flux identities for a sheared moving cut

The conversion to angular coordinates uses the two orthonormal frame
components, never a division by the polar area factor. All identities
therefore include the poles.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

open scoped InnerProductSpace

lemma polar_add (v w : V3) (θ φ : ℝ) :
    polar (v + w) θ φ = polar v θ φ + polar w θ φ := by
  simp only [polar, add_dotProduct, mkE2, add_smul]
  abel

lemma polar_sub (v w : V3) (θ φ : ℝ) :
    polar (v - w) θ φ = polar v θ φ - polar w θ φ := by
  simp only [polar, sub_dotProduct, mkE2_sub]

lemma polar_smul (c : ℝ) (v : V3) (θ φ : ℝ) :
    polar (c • v) θ φ = c • polar v θ φ := by
  simp only [polar, smul_dotProduct, smul_eq_mul, smul_mkE2]

lemma polar_proj (v : V3) (θ φ : ℝ) :
    polar (tproj (nVec θ φ) v) θ φ = polar v θ φ := by
  rw [polar, polar, tproj_dot_tan (frameS θ φ).hux, tproj_dot_tan (frameS θ φ).hvx]

lemma polar_diff (f : V3 → ℝ) (θ φ : ℝ) :
    polar (tgrad f (nVec θ φ)) θ φ = polarDiff f θ φ := by
  rw [polar, tgrad_dot_eθ, tgrad_dot_eφ]
  rfl

lemma polar_inner (v : V3) {w : V3} {θ φ : ℝ} (hw : w ⬝ᵥ nVec θ φ = 0) :
    inner ℝ (polar v θ φ) (polar w θ φ) = v ⬝ᵥ w := by
  rw [polar, polar, inner_mkE2, (frameS θ φ).dot_eq v w, hw, mul_zero, add_zero]

lemma polar_square {v : V3} {θ φ : ℝ} (hv : v ⬝ᵥ nVec θ φ = 0) :
    ‖polar v θ φ‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, polar_inner _ hv]

lemma polar_cont {V : V3 → V3} (hV : Continuous V) :
    Continuous fun p : ℝ × ℝ => polar (V (nVec p.1 p.2)) p.1 p.2 :=
  continuous_mkE2 ((hV.comp continuous_nVec).dotProduct continuous_eθ)
    ((hV.comp continuous_nVec).dotProduct continuous_eφ)

lemma flux_pairing (f : V3 → ℝ) (v : V3) (θ φ : ℝ) :
    let x := nVec θ φ
    fderiv ℝ f x (eθ θ φ) * (sin θ * (v ⬝ᵥ eθ θ φ)) +
      fderiv ℝ f x (sin θ • eφ θ φ) * (v ⬝ᵥ eφ θ φ) =
      sin θ * (tgrad f x ⬝ᵥ v) := by
  dsimp only
  rw [(frameS θ φ).dot_eq (tgrad f _) v, tgrad_tan _ _ (nVec_unit θ φ), tgrad_dot_eθ, tgrad_dot_eφ,
    map_smul, smul_eq_mul]
  ring

namespace GraphCoframe

variable (G : GraphCoframe)

lemma polar_delay (θ φ : ℝ) :
    polar (G.du (nVec θ φ)) θ φ = polarDiff G.u θ φ := polar_diff _ _ _

lemma polar_slope (θ φ : ℝ) :
    let x := nVec θ φ
    polar (G.dR x) θ φ - polar (G.du x) θ φ = polar (G.k x) θ φ := by
  dsimp only
  rw [dR, polar_add, add_sub_cancel_right]

lemma polar_k2 (θ φ : ℝ) :
    let x := nVec θ φ
    G.k2 x = ‖polar (G.dR x) θ φ - polar (G.du x) θ φ‖ ^ 2 := by
  dsimp only
  rw [G.polar_slope, polar_square (G.k_tan (nVec_unit θ φ))]
  rfl

lemma flux_delay (θ φ : ℝ) :
    let x := nVec θ φ
    fderiv ℝ G.u x (eθ θ φ) * (sin θ * (G.Hg x ⬝ᵥ eθ θ φ)) +
      fderiv ℝ G.u x (sin θ • eφ θ φ) * (G.Hg x ⬝ᵥ eφ θ φ) =
    sin θ * (inner ℝ (polar (G.du x) θ φ) (polar (G.dR x) θ φ) / (G.T x + G.u x)) := by
  dsimp only
  rw [flux_pairing, polar_inner _ (G.dR_tan (nVec_unit θ φ)), ← G.R_eq,
    Hg, dotProduct_smul, smul_eq_mul, du]
  ring

end GraphCoframe

namespace Smooth

variable {G : GraphCoframe} {F : Fields} (h : Smooth G.T G.u G.D F)
include h

theorem seam_flux (θ φ : ℝ) :
    let x := nVec θ φ
    fderiv ℝ G.T x (eθ θ φ) *
      (sin θ * (G.Hg x ⬝ᵥ eθ θ φ) - jfθ G.H (G.T x) θ φ) +
    fderiv ℝ G.T x (sin θ • eφ θ φ) *
      (G.Hg x ⬝ᵥ eφ θ φ - jfφ G.H (G.T x) θ φ) =
    sin θ * ((G.T x + G.u x) ^ 2 *
      (2 * G.k2 x / (G.T x + G.u x) ^ 3 - G.bkk x)) := by
  dsimp only
  rw [← G.R_eq, ← h.dGamma, GraphCoframe.k, ← flux_pairing]
  simp only [jfθ, jfφ, sub_dotProduct, mul_sub]

end Smooth

namespace FittedMomentumCone

variable (K : FittedMomentumCone)

lemma polar_Z (θ φ : ℝ) :
    let x := nVec θ φ
    polar (K.Z x) θ φ = polar (K.fields.Wout (K.T x) x) θ φ +
      (1 / (K.T x + K.u x)) • polar (K.du x) θ φ := by
  dsimp only
  rw [Z, polar_add, polar_proj, polar_smul, K.R_eq]

lemma flux_torsion (θ φ : ℝ) :
    let x := nVec θ φ
    fderiv ℝ K.T x (eθ θ φ) * jfθ (K.J K.torsion) (K.T x) θ φ +
      fderiv ℝ K.T x (sin θ • eφ θ φ) * jfφ (K.J K.torsion) (K.T x) θ φ =
    sin θ * ((K.T x + K.u x) ^ 2 * K.wk x) := by
  dsimp only
  rw [jfθ, jfφ, flux_pairing, dotProduct_comm (tgrad _ _),
    K.J_seam K.torsion θ φ (tgrad_tan K.T _ (nVec_unit θ φ)), ← K.R_eq, wk,
    mul_div_cancel₀ _ (pow_ne_zero _ (K.R_pos _).ne'), dotProduct_comm (K.torsion _)]
  rfl

lemma flux_Z (θ φ : ℝ) :
    let x := nVec θ φ
    (fderiv ℝ K.T x (eθ θ φ) + fderiv ℝ K.u x (eθ θ φ)) * (sin θ * (K.Z x ⬝ᵥ eθ θ φ)) +
    (fderiv ℝ K.T x (sin θ • eφ θ φ) + fderiv ℝ K.u x (sin θ • eφ θ φ)) *
      (K.Z x ⬝ᵥ eφ θ φ) =
      sin θ * inner ℝ (polar (K.dR x) θ φ) (polar (K.Z x) θ φ) := by
  dsimp only
  rw [polar_inner _ (K.Z_tan (nVec_unit θ φ)), GraphCoframe.dR, add_dotProduct,
    GraphCoframe.k, GraphCoframe.du, mul_add, ← flux_pairing, ← flux_pairing]
  ring

lemma divZ_flux (θ φ : ℝ) :
    sin θ * divS K.Z θ φ = bFθ' K.Z θ φ + bFφ' K.Z θ φ := by
  rw [bF_sum, K.Z_tan (nVec_unit θ φ), mul_zero, sub_zero]

lemma graph_pairing (θ φ : ℝ) :
    let x := nVec θ φ
    (K.T x + K.u x)^2 * (K.wk x - K.bkk x) =
      inner ℝ (polar (K.Z x) θ φ - (1 / (K.T x + K.u x)) • polar (K.dR x) θ φ)
        (polar (K.dR x) θ φ - polar (K.du x) θ φ) := by
  dsimp only
  rw [← K.R_eq, K.torsion_graph, K.polar_slope, ← polar_smul, ← polar_sub,
    polar_inner _ (K.k_tan (nVec_unit θ φ))]
  rfl

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
