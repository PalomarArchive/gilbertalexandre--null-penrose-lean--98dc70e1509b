module

public import NullPenrose.Uniformization.SkyAmbient

/-!
# Positive global diffeomorphisms on the sky

A uniformly small derivative perturbation of the identity gives a global
homeomorphism by the contraction principle and a continuously
differentiable inverse by local inversion. The radius-preserving
extension restricts this inverse to the unit sphere. Orientation is
tested on every positively oriented orthonormal frame.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open Filter Topology Function Matrix
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK

section Global

open scoped NNReal

/-- Small derivative perturbations of the identity are bijective with
an inverse of the same differentiability class. -/
theorem global_inverse {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [FiniteDimensional ℝ U] [Nontrivial U] {f : U → U} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hd : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ U‖ < 1/2) (hn : n ≠ 0) :
    ∃ g : U ≃ₜ U, (g : U → U) = f ∧ ContDiff ℝ n (g.symm : U → U) := by
  let L := ContinuousLinearEquiv.refl ℝ U
  have h₁ : ApproximatesLinearOn f (L : U →L[ℝ] U) Set.univ (1/2) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith, lipschitzOnWith_univ]
    have hdf := hf.differentiable hn
    apply lipschitzWith_of_nnNorm_fderiv_le (hdf.sub (L : U →L[ℝ] U).differentiable)
    intro x
    rw [fderiv_sub (hdf x) (L : U →L[ℝ] U).differentiableAt, ContinuousLinearMap.fderiv]
    exact_mod_cast (hd x).le
  have h₂ : (1/2 : ℝ≥0) < ‖(L.symm : U →L[ℝ] U)‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ U‖₊⁻¹
    norm_num
  let g := h₁.toHomeomorph f (Or.inr h₂)
  have he : (g : U → U) = f := rfl
  refine ⟨g, he, contDiff_iff_contDiffAt.mpr fun x => ?_⟩
  let D := fderiv ℝ f (g.symm x)
  have hi : Injective D := by
    apply (LinearMap.ker_eq_bot (f := D.toLinearMap)).mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    change D u = 0 at hu
    by_contra hn
    have ht := (D - ContinuousLinearMap.id ℝ U).le_opNorm u
    rw [sub_apply, hu, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at ht
    have hs : ‖D - ContinuousLinearMap.id ℝ U‖ < 1 := (hd _).trans (by norm_num)
    exact (not_lt.mpr ht) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hs)
  let A : U ≃L[ℝ] U := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hi))
  have hc : ContDiffAt ℝ n (g : U → U) (g.symm x) := by rw [he]; exact hf.contDiffAt
  have hA : HasFDerivAt (g : U → U) (A : U →L[ℝ] U) (g.symm x) := by
    rw [he]
    exact (hf.differentiable hn _).hasFDerivAt
  exact g.toOpenPartialHomeomorph.contDiffAt_symm (Set.mem_univ _) hA hc

end Global


/-- The compact family of oriented orthonormal frames on the sky. -/
def frames : Set (Sph × Sph × Sph) :=
  {p | Frame (pt p.1) (pt p.2.1) (pt p.2.2)}

lemma frames_compact : IsCompact frames := by
  have hu := continuous_pt.comp (continuous_fst (Y := Sph × Sph))
  have hv : Continuous (fun p : Sph × Sph × Sph => pt p.2.1) :=
    continuous_pt.comp (continuous_fst.comp continuous_snd)
  have hx : Continuous (fun p : Sph × Sph × Sph => pt p.2.2) :=
    continuous_pt.comp (continuous_snd.comp continuous_snd)
  have hd : Continuous (fun p : Sph × Sph × Sph => pt p.1 ⬝ᵥ pt p.2.1) := by
    simp only [dot3]
    fun_prop
  have hc : Continuous (fun p : Sph × Sph × Sph => pt p.1 ⨯₃ pt p.2.1) := by
    simp only [cross_apply]
    fun_prop
  have he : frames = {p : Sph × Sph × Sph | pt p.1 ⬝ᵥ pt p.2.1 = 0} ∩
      {p | pt p.1 ⨯₃ pt p.2.1 = pt p.2.2} := by
    ext p
    exact ⟨fun h => ⟨h.huv, h.hx⟩, fun h =>
      ⟨pt_dot_self _, pt_dot_self _, h.1, h.2⟩⟩
  rw [he]
  exact ((isClosed_eq hd continuous_const).inter (isClosed_eq hc hx)).isCompact

def orientation (z : E × Sph × Sph × Sph) :=
  triple (fderiv ℝ (ambient z.1) (pt z.2.2.2) (pt z.2.1))
    (fderiv ℝ (ambient z.1) (pt z.2.2.2) (pt z.2.2.1))
    (ambient z.1 (pt z.2.2.2))

lemma orientation_cont : Continuous orientation := by
  have hp := continuous_pt
  have h : Continuous (fun z : E × Sph × Sph × Sph => (z.1, pt z.2.2.2)) := by fun_prop
  have hD := ambient_der_joint.comp h
  have hA := ambient_joint.comp h
  have hu : Continuous (fun z : E × Sph × Sph × Sph =>
      fderiv ℝ (ambient z.1) (pt z.2.2.2) (pt z.2.1)) := hD.clm_apply (by fun_prop)
  have hv : Continuous (fun z : E × Sph × Sph × Sph =>
      fderiv ℝ (ambient z.1) (pt z.2.2.2) (pt z.2.2.1)) := hD.clm_apply (by fun_prop)
  have hw : Continuous (fun z : E × Sph × Sph × Sph => ambient z.1 (pt z.2.2.2)) := hA
  unfold orientation
  simp only [triple_apply]
  fun_prop

lemma point_of_unit {u : V3} (h : u ⬝ᵥ u = 1) : ∃ y, pt y = u := by
  obtain ⟨θ, φ, rfl⟩ := exists_nVec_eq h
  exact ⟨skyPt (θ, φ), rfl⟩

/-- Positivity for every oriented orthonormal tangent pair. -/
def Positive (F : V3 → V3) : Prop :=
  ∀ (x : Sph) (u v : V3), Frame u v (pt x) →
    0 < triple (fderiv ℝ F (pt x) u) (fderiv ℝ F (pt x) v) (F (pt x))

theorem eventually_positive : ∀ᶠ e in 𝓝 (0 : E), Positive (changeSky e) := by
  have ho : IsOpen {z | 0 < orientation z} := isOpen_lt continuous_const orientation_cont
  have hz (p) (hp : p ∈ frames) : 0 < orientation (0, p) := by
    have h : Frame (pt p.1) (pt p.2.1) (pt p.2.2) := hp
    simp [orientation, fderiv_id, h.triple_uvx]
  filter_upwards [tube frames_compact ho hz] with e he x u v F
  obtain ⟨a, rfl⟩ := point_of_unit F.hu
  obtain ⟨b, rfl⟩ := point_of_unit F.hv
  have hu : pt x ⬝ᵥ pt a = 0 := by rw [dotProduct_comm, F.hux]
  have hv : pt x ⬝ᵥ pt b = 0 := by rw [dotProduct_comm, F.hvx]
  rw [← ambient_tangent e hu, ← ambient_tangent e hv, ← ambient_pt]
  exact he (a,b,x) F

/-- A radius-preserving ambient homeomorphism restricts to a sky homeomorphism. -/
def restrictSky (g : V3 ≃ₜ V3) (h : ∀ u, ‖lift (g u)‖ = ‖lift u‖) : Sph ≃ₜ Sph where
  toFun x := ⟨lift (g (pt x)), mem_sphere_zero_iff_norm.mpr
    ((h (pt x)).trans (norm_sph x))⟩
  invFun y := ⟨lift (g.symm (pt y)), mem_sphere_zero_iff_norm.mpr (by
    rw [← h, g.apply_symm_apply, lift_pt, norm_sph])⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg lift (g.symm_apply_apply (pt x))
  right_inv y := by
    apply Subtype.ext
    exact congrArg lift (g.apply_symm_apply (pt y))
  continuous_toFun := (lift.continuous.comp (g.continuous.comp continuous_pt)).subtype_mk _
  continuous_invFun := (lift.continuous.comp (g.symm.continuous.comp continuous_pt)).subtype_mk _

/-- An orientation-preserving diffeomorphism of the actual sphere.
Regularity is expressed by continuously differentiable ambient extensions
for the map near the sphere and for its inverse. -/
structure PositiveDiffeo (F : V3 → V3) (n : WithTop ℕ∞ := 1) : Prop where
  smooth : ∀ x, ContDiffAt ℝ n F (pt x)
  positive : Positive F
  inverse : ∃ φ : Sph ≃ₜ Sph, ∃ G : V3 → V3, ContDiff ℝ n G ∧
    (∀ x, pt (φ x) = F (pt x)) ∧ ∀ y, pt (φ.symm y) = G (pt y)

/-- All sufficiently small normalized displacements give genuine
orientation-preserving diffeomorphisms, in one uniform neighborhood. -/
theorem eventually_diffeo : ∀ᶠ e in 𝓝 (0 : E), PositiveDiffeo (changeSky e) := by
  filter_upwards [eventually_small_derivative, eventually_positive] with e he hp
  obtain ⟨g, hg, hc⟩ := global_inverse (ambient_smooth e) he one_ne_zero
  have hn : ∀ u, ‖lift (g u)‖ = ‖lift u‖ := by rw [hg]; exact ambient_norm e
  refine ⟨changeSky_C1 e, hp, restrictSky g hn, g.symm, hc, fun x => ?_, fun _ => rfl⟩
  change g (pt x) = _
  rw [hg, ambient_pt]

end

end NullPenrose.Uniformization.Sky
