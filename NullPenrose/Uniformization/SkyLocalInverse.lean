module

public import NullPenrose.Uniformization.SkyPullback

/-!
# Local metric inversion with the six orthogonality constraints

The trace-free part of the linear equation is solved by the normalized
conformal Killing inverse on the sphere. The trace then determines the
conformal exponent. Thus the differential of the actual exponential
pullback is bijective, and the Banach inverse function theorem applies
without spectral-model or differentiability hypotheses.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK GeometricPullback

lemma deformation_zero {e : E} (he : variation jets e = 0)
    {x : Sph} {u v : V3} (hu : pt x ⬝ᵥ u = 0) (hv : pt x ⬝ᵥ v = 0) :
    2 * e.1 x * (u ⬝ᵥ v) + deform (field e) (pt x) u v = 0 := by
  rw [← variation_tangent _ hu hv, he, mat_zero, zero_apply, zero_dotProduct]

lemma displacement_zero {e : E} (he : variation jets e = 0) : e.2 = 0 := by
  have hk (x : Sph) (u v : V3) (hu : pt x ⬝ᵥ u = 0) (hv : pt x ⬝ᵥ v = 0) :
      confKilling (field e) (pt x) u v = 0 := by
    have ht : TF (pt x) 0 := ⟨by simp, by simp, by simp⟩
    have hoff (p q : V3) (hp : pt x ⬝ᵥ p = 0) (hq : pt x ⬝ᵥ q = 0) (hpq : p ⬝ᵥ q = 0) :
        fderiv ℝ (field e) (pt x) p ⬝ᵥ q + fderiv ℝ (field e) (pt x) q ⬝ᵥ p =
          2 * ((0 : End3) p ⬝ᵥ q) := by
      have h := deformation_zero he hp hq
      rw [hpq, mul_zero, zero_add, deform, dotProduct_comm p] at h
      simpa using h
    simpa using offdiag_to_confKilling (pt_dot_self x) ht hoff hu hv
  have h := normalized_kernel (field_regular e) (field_gauge e) hk
  apply W_ext
  intro x
  simpa [field] using h x

lemma linear_kernel {e : E} (he : variation jets e = 0) : e = 0 := by
  have hd := displacement_zero he
  have hx : field e = fun _ => 0 := by
    funext p
    simp [field, hd, extension]
  refine Prod.ext ?_ hd
  change e.1 = 0
  ext x
  obtain ⟨u, v, F⟩ := frame_at (pt_dot_self x)
  have hu : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm, F.hux]
  have h := deformation_zero he hu hu
  rw [F.hu, hx, deform] at h
  simpa using h

theorem linear_injective : Injective (variation jets) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply linear_kernel
  rw [← pull_fderiv, map_sub, pull_fderiv, pull_fderiv, hab, sub_self]

/-- The change from an arbitrary ambient extension to the normalized
radial extension preserves the conformal Killing operator. -/
theorem bundle_confKilling {Y : V3 → V3} (h : Field Y) (hg : Gauge (Y ∘ pt))
    {x : Sph} {u v : V3} (hu : pt x ⬝ᵥ u = 0) (hv : pt x ⬝ᵥ v = 0) :
    confKilling (extension (bundle h hg).val.1) (pt x) u v = confKilling Y (pt x) u v := by
  obtain ⟨p, q, F⟩ := frame_at (pt_dot_self x)
  have hp : pt x ⬝ᵥ p = 0 := by rw [dotProduct_comm, F.hux]
  have hq : pt x ⬝ᵥ q = 0 := by rw [dotProduct_comm, F.hvx]
  have hj : IsJet (bundle h hg).val := (bundle h hg).property
  simp only [confKilling, deform, F.divA_eq, hj.fderiv_pt,
    bundle_mat h hg hu, bundle_mat h hg hv, bundle_mat h hg hp, bundle_mat h hg hq]

/-- Solve the trace-free equation, then the scalar trace equation. -/
theorem linear_surjective {A : M} (ha : Covariant A) : ∃ e, variation jets e = A := by
  obtain ⟨Y, hY, hg, hc, _⟩ := normalized_inverse (datum_tensor A) (datum_tf ha)
  let b := bundle hY hg
  let e : E := ((1/4:ℝ) • tr A - (1/2:ℝ) • tr b.val.2, b)
  refine ⟨e, Covariant.ext (variation_covariant e) ha ?_⟩
  intro x u v hu hv
  have hck : confKilling (field e) (pt x) u v =
      mat A x u ⬝ᵥ v - tr A x / 2 * (u ⬝ᵥ v) :=
    (bundle_confKilling hY hg hu hv).trans ((hc x u v hu hv).trans (datum_apply A hu v))
  have hd : divA (field e) (pt x) = tr b.val.2 x := field_div b x
  rw [confKilling, hd] at hck
  rw [variation_tangent e hu hv]
  have he : e.1 x = (1/4:ℝ) * tr A x - (1/2:ℝ) * tr b.val.2 x := rfl
  rw [he]
  linear_combination hck

theorem linear_range : Set.range (variation jets) = (H : Set M) := by
  ext A
  exact ⟨by rintro ⟨e, rfl⟩; exact variation_covariant e, fun h => linear_surjective h⟩

/-- The physical metric equation on tangent vectors. -/
def Uniformizes (A : M) (e : E) : Prop :=
  ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
    mat A x u ⬝ᵥ v = Real.exp (2 * e.1 x) *
      (fderiv ℝ (changeSky e) (pt x) u ⬝ᵥ fderiv ℝ (changeSky e) (pt x) v)

lemma uniformizes_iff {A : M} (ha : Covariant A) (e : E) :
    Uniformizes A e ↔ pull jets e = A := by
  constructor
  · intro h
    exact Covariant.ext (pull_covariant e) ha fun x u v hu hv =>
      (pull_tangent e hu hv).trans (h x u v hu hv).symm
  · rintro rfl x u v hu hv
    exact pull_tangent e hu hv

/-- Local nonlinear inversion on the full space of Hölder symmetric
tensors. Every solution in the fixed neighborhood is unique. -/
theorem inverse_near_round :
    ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 (0 : E),
      ∀ A : M, Covariant A → ‖A - round‖ < ε →
        ∃ e ∈ U, Uniformizes A e ∧ ‖e‖ ≤ C * ‖A - round‖ ∧
          ∀ g ∈ U, Uniformizes A g → g = e := by
  obtain ⟨ε, hε, C, hC, U, hU, h⟩ := local_pull jets H
    (fun e => pull_covariant e) linear_injective linear_range
  rw [round_eq] at h
  refine ⟨ε, hε, C, hC, U, hU, fun A ha hεA => ?_⟩
  obtain ⟨e, he, hp, hn, hu⟩ := h A ha hεA
  exact ⟨e, he, (uniformizes_iff ha e).mpr hp, hn,
    fun g hg hga => hu g hg ((uniformizes_iff ha g).mp hga)⟩

end

end NullPenrose.Uniformization.Sky
