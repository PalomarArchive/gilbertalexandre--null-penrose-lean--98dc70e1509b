module

public import NullPenrose.ShearedComplete.PolarRegularity

/-!
# Recovering the focusing density and the vector momentum equation

The second radial derivative of the interior coframe determines the scalar
matter density. The full momentum equation determines the mixed current in
both angular directions.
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

def E₂ (X : ShearRay) (s : ℝ) : M2 := ofPM (X.α₂ s) (X.β₂ s)

lemma product_trace (α β γ δ : ℂ) :
    (ofPM γ δ * adj (ofPM α β)) 0 0 + (ofPM γ δ * adj (ofPM α β)) 1 1 =
    2 * ((starRingEnd ℂ) α * γ - (starRingEnd ℂ) β * δ).re := by
  simp [ofPM, adj, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma product_twist (α β γ δ : ℂ) :
    (ofPM γ δ * adj (ofPM α β)) 1 0 - (ofPM γ δ * adj (ofPM α β)) 0 1 =
    2 * ((starRingEnd ℂ) α * γ - (starRingEnd ℂ) β * δ).im := by
  simp [ofPM, adj, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma det_E_pos (X : ShearRay) {s : ℝ} (hs : 0 ≤ s) : 0 < (E X s).det := by
  rw [det_E]
  exact X.ρ_pos hs

lemma expansion_matrix (X : ShearRay) (s : ℝ) :
    expansion X s = E₁ X s * inverse (E X s) := by
  rw [inverse, Matrix.mul_smul]
  rfl

lemma expansion_symm {X : ShearRay} {s : ℝ} (hs : s ∈ Ioo 0 X.T) :
    expansion X s 1 0 = expansion X s 0 1 := by
  have h := product_twist (X.α s) (X.β s) (X.α₁ s) (X.β₁ s)
  rw [X.hcof _ hs, mul_zero, sub_eq_zero] at h
  rw [expansion, Matrix.smul_apply, Matrix.smul_apply, E₁, E, h]

lemma physical_derivative {X : ShearRay} {s : ℝ} (hs : s ∈ Ioo 0 X.T) (i k : Fin 2) :
    HasDerivAt (fun t => E X t i k) ((expansion X s * E X s) i k) s := by
  rw [expansion_matrix, Matrix.mul_assoc, inverse_left _ (det_E_pos X hs.1.le).ne',
    Matrix.mul_one]
  exact NonzeroImpactRay.hasDerivAt_ofPM (X.hα _ hs.1.le) (X.hβ _ ⟨hs.1.le, hs.2⟩) _ _

lemma matter_trace {X : ShearRay} {s : ℝ} (hs : s ∈ Ioo 0 X.T) :
    -((E₂ X s * inverse (E X s)) 0 0 + (E₂ X s * inverse (E X s)) 1 1) / 2 = X.j s := by
  have h := product_trace (X.α s) (X.β s) (X.α₂ s) (X.β₂ s)
  rw [X.htwist _ hs, Complex.ofReal_re] at h
  have hp := X.ρ_pos hs.1.le
  rw [inverse, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_add, det_E, E, E₂, h]
  change -((X.ρ s)⁻¹ * (2 * -(X.j s * X.ρ s))) / 2 = X.j s
  field_simp

namespace Polar

variable (S : Polar)

def acceleration (z : Base) := radial S.velocity z

def j (z : Base) := -Screen.tr z.2 ((S.acceleration z).comp (S.inv z)) / 2

lemma acceleration_cont : Continuous S.acceleration := radial_cont S.velocity_C1

lemma j_cont : Continuous S.j := by
  have hc := (contDiff_zero.mpr S.acceleration_cont).clm_comp (S.inv_C2.of_le (by norm_num))
  exact (Screen.tr_smooth contDiff_snd hc).continuous.neg.div_const _

variable (ω : ℝ × ℝ) {s : ℝ}

lemma block_acceleration (hs : s ∈ Icc 0 (S.X ω).T) :
    block (axes ω) (S.acceleration (s,nVec ω.1 ω.2)) = E₂ (S.X ω) s := by
  exact block_radial_eq S.velocity_C1 (S.X ω).hT
    (fun _ h => S.block_velocity ω h)
    (fun t ht => NonzeroImpactRay.hasDerivAt_ofPM ((S.X ω).hα₂ t ht) ((S.X ω).hβ₂ t ht))
    (NonzeroImpactRay.continuousOn_ofPM (S.hα₂c ω) (S.hβ₂c ω)) _ hs

lemma j_eq (hs : s ∈ Icc 0 (S.X ω).T) : S.j (s,nVec ω.1 ω.2) = (S.X ω).j s := by
  have hc : Continuous (fun t => S.j (t,nVec ω.1 ω.2)) :=
    S.j_cont.comp (continuous_id.prodMk continuous_const)
  refine close_eq (S.X ω).hT hc.continuousOn (S.X ω).hjc (fun t ht => ?_) hs
  let H := (S.acceleration (t,nVec ω.1 ω.2)).comp (S.inv (t,nVec ω.1 ω.2))
  have hm : block (axes ω) H = E₂ (S.X ω) t * inverse (E (S.X ω) t) := by
    unfold H
    rw [block_comp (axes_frame ω) _ _
      (fun _ => S.inv_tan (nVec_dot_self _ _) _ _), S.block_inv ω (Ioo_subset_Icc_self ht),
      S.block_acceleration ω (Ioo_subset_Icc_self ht)]
  change -Screen.tr (nVec ω.1 ω.2) H / 2 = _
  rw [Screen.tr_eq (axes_frame ω)]
  change -(block (axes ω) H 0 0 + block (axes ω) H 1 1) / 2 = _
  rw [hm]
  exact matter_trace ht

end Polar

namespace Physical

open Polar

variable (S : Physical)

def derivativeForm (ω : ℝ × ℝ) (s : ℝ) : Plane :=
  L (S.d ω s) - P (E (S.X ω) s) (components S.W ω s)

def plusForm (ω : ℝ × ℝ) (s : ℝ) : Plane :=
  L (S.d ω s) + P (E (S.X ω) s) (components S.W ω s)

theorem vector_equation (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (S.X ω).T) (i : Fin 2) :
    HasDerivAt (fun t => S.derivativeForm ω t i)
      ((expansion (S.X ω) s *ᵥ S.plusForm ω s) i -
        P (E (S.X ω) s) (components S.Jm ω s) i) s := by
  obtain ⟨dA,hd,hw⟩ := S.momentum ω s hs
  have h := hasDerivAt_difference (E := E (S.X ω)) (w := components S.W ω)
    (d := S.d ω) (det_E_pos _ hs.1.le).ne' (expansion_symm hs)
    (physical_derivative hs) hd hw i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact h

end Physical


end

end NullPenrose.ShearedFit
