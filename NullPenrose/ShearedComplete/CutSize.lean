module

public import NullPenrose.ShearedComplete.CutSlots

/-!
# # A local electric constraint controls the fitted horizon radii

For any fixed positive time the transport velocity of a comparison
beam is O(1/a), uniformly in its angle and impact. Thus a sharp sequence
with unbounded a would force the physical electric component to vanish.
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


namespace Radiation.Cut

lemma matrix_bound (X : D3Ray) (s : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 s, ∀ a i j, |Turn.matrix a (X.M t) i j| ≤ K := by
  have h := ((X.continuousOn_α.norm).add (X.continuousOn_β.norm)).mono
    (show Icc (0:ℝ) s ⊆ Ici 0 from Icc_subset_Ici_self)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine ⟨max K 0,le_max_right _ _,fun t ht a i j => ?_⟩
  have hm : ‖Turn.phase a * X.β t‖ = ‖X.β t‖ := by
    rw [norm_mul,Complex.norm_def (Turn.phase a),Turn.norm_phase,Real.sqrt_one,one_mul]
  let z := X.α t
  let w := Turn.phase a * X.β t
  have hb : ‖z‖ + ‖w‖ ≤ K := by
    rw [show ‖w‖ = ‖X.β t‖ from hm]
    exact (Real.le_norm_self _).trans (hK t ht)
  apply le_trans _ (le_max_left _ _)
  rw [D3Ray.M,Turn.matrix_ofPM]
  change |ofPM z w i j| ≤ K
  have h₁ := abs_le.mp (Complex.abs_re_le_norm z)
  have h₂ := abs_le.mp (Complex.abs_im_le_norm z)
  have h₃ := abs_le.mp (Complex.abs_re_le_norm w)
  have h₄ := abs_le.mp (Complex.abs_im_le_norm w)
  fin_cases i <;> fin_cases j <;> simp [ofPM,abs_le] <;> constructor <;> linarith


lemma Y_bound (N : Beam) {s K : ℝ} (hs : 0 ≤ s)
    (hK : ∀ t ∈ Icc 0 s, ∀ i j, |N.M t i j| ≤ K) (i : Fin 2) :
    |N.Y s i| ≤ (16*K*s)/N.a := by
  have ha := N.h.ha
  have hk : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨le_rfl,hs⟩ 0 0)
  have hi : ‖∫ t in (0:ℝ)..s, N.srcX i t‖ ≤ (4/N.a^2*K)*|s-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hs] at ht
    rw [Real.norm_eq_abs,Beam.srcX,abs_mul]
    have hr := N.h.ge ht.1.le
    have hm : |N.κ t| ≤ 4 / N.a ^ 2 := (k_bound N.θ ha hr).trans (by gcongr)
    exact mul_le_mul hm (hK t ⟨ht.1.le,ht.2⟩ 0 i) (abs_nonneg _) (by positivity)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs] at hi
  rw [Beam.Y,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg N.hd]
  have hd : N.d ≤ 4 * N.a := by
    simpa only [Real.sqrt_sq N.hd] using N.h.sqrt_le
  refine (mul_le_mul hd hi (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)


lemma U_bound (N : Beam) {s K : ℝ} (hs : 0 ≤ s)
    (hK : ∀ t ∈ Icc 0 s, ∀ i j, |N.M t i j| ≤ K) (i : Fin 2) :
    |N.Uvec s i| ≤ (32*K^2*s/N.ρ s)/N.a := by
  have hr := N.ρ_pos hs
  have hk := (abs_nonneg _).trans (hK s ⟨hs,le_rfl⟩ 0 0)
  have he (i j k : Fin 2) : |N.M s i j * N.Y s k| ≤ K * (16*K*s/N.a) := by
    rw [abs_mul]
    exact mul_le_mul (hK s ⟨hs,le_rfl⟩ i j) (Y_bound N hs hK k) (abs_nonneg _) hk
  have hx : |P (N.M s) (N.Y s) i| ≤ K*(16*K*s/N.a) + K*(16*K*s/N.a) := by
    fin_cases i
    · exact (abs_sub _ _).trans (add_le_add (he 1 1 0) (he 1 0 1))
    exact (abs_sub _ _).trans (add_le_add (he 0 0 1) (he 0 1 0))
  rw [Beam.Uvec,RN.displacement,Pi.smul_apply,smul_eq_mul,N.M_det,abs_mul,abs_of_pos (one_div_pos.mpr hr)]
  exact (mul_le_mul_of_nonneg_left hx (one_div_pos.mpr hr).le).trans (le_of_eq (by ring))


lemma pair_bound (N : Beam) {s K : ℝ} (hs : 0 ≤ s)
    (hK : ∀ t ∈ Icc 0 s, ∀ i j, |N.M t i j| ≤ K)
    (he : Complex.normSq (N.ε s) ≤ N.j s) :
    |Maxwell.pair (N.ε s) (N.Uvec s)| ≤ (64*K^2*s*√(N.j s)/N.ρ s)/N.a := by
  have hε (a : ℝ) (ha : |a| ≤ ‖N.ε s‖) (i) :
      |a * N.Uvec s i| ≤ √(N.j s) * ((32*K^2*s/N.ρ s)/N.a) := by
    rw [abs_mul]
    refine mul_le_mul ?_ (U_bound N hs hK i) (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [Complex.norm_def] at ha
    exact ha.trans (Real.sqrt_le_sqrt he)
  exact ((abs_add_le _ _).trans (add_le_add (hε _ (Complex.abs_re_le_norm _) 0)
    (hε _ (Complex.abs_im_le_norm _) 1))).trans (le_of_eq (by ring))


lemma field_bound {θ : Voltage} (Z : Test θ) (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    |Z.φ₁ s (sky ω)| ≤ 1/Z.a := by
  have h := Z.domain ω
  have hr := h.ge hs
  have hd := h.D_le hr
  obtain ⟨hc,hc'⟩ := charge_bounds θ Z.ha
  have hp := Z.ha
  have hn : 0 ≤ D θ Z.a (Z.y (sky ω)) (R θ Z.a (Z.y (sky ω)) s) := Real.sqrt_nonneg _
  rw [Test.φ₁,Test.radius,q₀,abs_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_right (by positivity) hd).trans
  refine le_trans (b := Z.a/Z.a^2) ?_ ?_
  · gcongr
  exact le_of_eq (by field_simp)

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
