module

public import NullPenrose.Uniformization.SphericalExp
public import NullPenrose.Uniformization.ConformalSphere

/-!
# Geometric differential in Lemma 13

Here the nonlinear map is fixed by the spherical exponential and the
metric pullback formula. Linear maps read out the components of a field and
its first derivatives in two specified directions. The regularity space
of coefficients is a real commutative Banach algebra. For example, one
can work over the bundle of pairs of tangent vectors so that all tensor
components are treated at once, without choosing a global frame.

Smoothness and the strict differential are proved for the nonlinear map.
The linear problem of solving the conformal Killing equation with a
norm estimate remains an input to the local inverse theorem.
-/

@[expose] public section

namespace NullPenrose.Uniformization.GeometricPullback

noncomputable section

open NormedSpace Filter Topology
open NullPenrose.SphereCalculus NullPenrose.Potential SphericalExp

variable {A E : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Position, test directions, scalar variation, tangent field and its two
ambient directional derivatives. -/
structure Jets (E A : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormedAlgebra ℝ A] where
  x : Vec A
  u : Vec A
  v : Vec A
  Λ : E →L[ℝ] A
  X : E →L[ℝ] Vec A
  U : E →L[ℝ] Vec A
  V : E →L[ℝ] Vec A

variable (x u : Vec A) (X U : E →L[ℝ] Vec A) (J : Jets E A)

/-- Differential of the angular map `x ↦ expₓ X` along `u`. -/
def moved (e : E) := fderiv ℝ skyExp (x, X e) (u, U e)

/-- Metric evaluated on the two directions after the pointwise change
of angular coordinates and conformal dilation. -/
def pull (e : E) : A :=
  exp (2 * J.Λ e) * (moved J.x J.u J.X J.U e ⬝ᵥ moved J.x J.v J.X J.V e)

/-- `2λγ + ℒ_X γ` in ambient components. -/
def variation (e : E) : A :=
  2 * J.Λ e * (J.u ⬝ᵥ J.v) + J.U e ⬝ᵥ J.v + J.u ⬝ᵥ J.V e

@[simp] lemma moved_zero : moved x u X U 0 = u := by
  simp [moved, d_skyExp_zero]

@[simp] lemma pull_zero : pull J 0 = J.u ⬝ᵥ J.v := by
  simp [pull]

lemma smooth_moved {n : WithTop ℕ∞} : ContDiff ℝ n (moved x u X U) := by
  have hd := (contDiff_skyExp (A := A) (n := n + 1)).fderiv_right (m := n) le_rfl
  exact (hd.comp (contDiff_const.prodMk X.contDiff)).clm_apply
    (contDiff_const.prodMk U.contDiff)

theorem smooth_pull {n : WithTop ℕ∞} : ContDiff ℝ n (pull J) := by
  refine (contDiff_expOp.comp (contDiff_const.mul J.Λ.contDiff)).mul ?_
  have hl := smooth_moved (n := n) J.x J.u J.X J.U
  have hr := smooth_moved (n := n) J.x J.v J.X J.V
  simp only [dotProduct, Fin.sum_univ_three]
  fun_prop

set_option maxHeartbeats 800000 in
lemma line_moved (e : E) :
    HasDerivAt (fun t : ℝ => moved x u X U (t • e)) (U e) 0 := by
  have hd := ((contDiff_skyExp (A := A) (n := 2)).fderiv_right
    (m := 1) (by norm_num)).differentiable one_ne_zero
  have hi := (hasDerivAt_const (0 : ℝ) x).prodMk (line_deriv (X e))
  have hj := (hasDerivAt_const (0 : ℝ) u).prodMk (line_deriv (U e))
  have h := ((hd (x, (0:ℝ) • X e)).hasFDerivAt.comp_hasDerivAt 0 hi).clm_apply hj
  simpa [moved, d_skyExp_zero, d2_skyExp_zero, Function.comp_def] using h

lemma line_conformal (e : E) :
    HasDerivAt (fun t : ℝ => exp (2 * J.Λ (t • e))) (2 * J.Λ e) 0 := by
  have h := (line_deriv (J.Λ e)).const_mul 2
  have hexp : HasFDerivAt exp (1 : A →L[ℝ] A) (2 * ((0 : ℝ) • J.Λ e)) := by
    simp only [zero_smul, mul_zero]
    exact hasFDerivAt_exp_zero
  simpa [Function.comp_def] using hexp.comp_hasDerivAt 0 h

omit [CompleteSpace A] in
lemma deriv_dot {f g : ℝ → Vec A} {a b : Vec A} {t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun r => f r ⬝ᵥ g r) (a ⬝ᵥ g t + f t ⬝ᵥ b) t := by
  let hi (i : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => A) i)
  have h (i : Fin 3) : HasDerivAt (fun r => f r i * g r i)
      (a i * g t i + f t i * b i) t :=
    ((hi i).hasFDerivAt.comp_hasDerivAt t hf).mul ((hi i).hasFDerivAt.comp_hasDerivAt t hg)
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((h 0).add (h 1)).add (h 2)).congr_deriv (by abel)

/-- First variation of the geometric map, including the terms from varying
both tangent arguments of the pullback. -/
theorem pull_fderiv (e : E) : fderiv ℝ (pull J) 0 e = variation J e := by
  have h := (line_conformal J e).mul
    (deriv_dot (line_moved J.x J.u J.X J.U e) (line_moved J.x J.v J.X J.V e))
  have ht := (((smooth_pull J (n := 1)).differentiable one_ne_zero ((0:ℝ) • e)).hasFDerivAt.comp_hasDerivAt
     0 (line_deriv e))
  simpa [variation, add_assoc] using ht.unique h

/-- Angular map defined on an ambient extension. Only tangent derivatives
are used to pull the metric back to the sphere. -/
def move (Y : V3 → V3) (p : V3) := expS p (Y p)

theorem move_unit {Y : V3 → V3} {p : V3} (hp : p ⬝ᵥ p = 1) (hY : p ⬝ᵥ Y p = 0) :
    move Y p ⬝ᵥ move Y p = 1 :=
  expS_unit hp hY

theorem smooth_move {Y : V3 → V3} {n : WithTop ℕ∞} (hY : ContDiff ℝ n Y) :
    ContDiff ℝ n (move Y) := by
  have h : move Y = fun p => skyExp (p, Y p) := funext fun _ => (skyExp_real _ _).symm
  rw [h]
  exact contDiff_skyExp.comp (contDiff_id.prodMk hY)

theorem fderiv_move {Y : V3 → V3} {p : V3} (hY : DifferentiableAt ℝ Y p) (w : V3) :
    fderiv ℝ (move Y) p w = fderiv ℝ skyExp (p, Y p) (w, fderiv ℝ Y p w) := by
  have hd := ((contDiff_skyExp (n := 1)).differentiable one_ne_zero
    (p, Y p)).hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk hY.hasFDerivAt)
  have h : move Y = skyExp ∘ (fun z => (id z, Y z)) := funext fun _ => (skyExp_real _ _).symm
  rw [h, hd.fderiv]
  rfl

variable (P : A →A[ℝ] ℝ)

lemma eval_exp (a : A) : P (exp a) = Real.exp (P a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact map_exp_of_mem_ball (𝕂 := ℝ) P P.continuous a
    ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)

/-- Evaluation of a field and its first jet at a test pair. -/
structure Represents (e : E) (Y : V3 → V3) : Prop where
  diff : DifferentiableAt ℝ Y (evalV P J.x)
  field : evalV P (J.X e) = Y (evalV P J.x)
  left : evalV P (J.U e) = fderiv ℝ Y (evalV P J.x) (evalV P J.u)
  right : evalV P (J.V e) = fderiv ℝ Y (evalV P J.x) (evalV P J.v)

/-- Evaluation gives the actual pullback by `exp X`, with both derivatives
computed on the angular map rather than supplied by a second metric. -/
theorem eval_pull {e : E} {Y : V3 → V3} (h : Represents J P e Y) :
    P (pull J e) = Real.exp (2 * P (J.Λ e)) *
      (fderiv ℝ (move Y) (evalV P J.x) (evalV P J.u) ⬝ᵥ
       fderiv ℝ (move Y) (evalV P J.x) (evalV P J.v)) := by
  rw [pull, map_mul, eval_exp, map_mul, map_ofNat, eval_dot]
  simp only [moved, eval_d_skyExp, h.field, h.left, h.right, fderiv_move h.diff]

theorem eval_variation {e : E} {Y : V3 → V3} (h : Represents J P e Y) :
    P (variation J e) = 2 * P (J.Λ e) * (evalV P J.u ⬝ᵥ evalV P J.v) +
      deform Y (evalV P J.x) (evalV P J.u) (evalV P J.v) := by
  simp only [variation, map_add, map_mul, map_ofNat, eval_dot, h.left, h.right, deform, add_assoc]

variable [CompleteSpace E] (H : Submodule ℝ A) [CompleteSpace H]

/-- Local uniformization in a closed metric subspace, with existence,
uniqueness and a linear estimate. The two linear hypotheses identify
the range of `2λγ + ℒ_X γ` and exclude its kernel. The open mapping
theorem supplies the inverse bound. -/
theorem local_pull (hm : ∀ e, pull J e ∈ H)
    (hinj : Function.Injective (variation J)) (hr : Set.range (variation J) = H) :
    ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 (0 : E),
      ∀ h ∈ H, ‖h - (J.u ⬝ᵥ J.v)‖ < ε →
        ∃ e ∈ U, pull J e = h ∧ ‖e‖ ≤ C * ‖h - (J.u ⬝ᵥ J.v)‖ ∧
          ∀ e' ∈ U, pull J e' = h → e' = e := by
  let Φ : E → H := fun e => ⟨pull J e, hm e⟩
  let D := (fderiv ℝ (pull J) 0).codRestrict H (fun e => by
    rw [pull_fderiv]
    change variation J e ∈ (H : Set A)
    rw [← hr]
    exact Set.mem_range_self e)
  have hD (e : E) : (D e : A) = variation J e := pull_fderiv J e
  have h₁ : Function.Injective D := by
    intro a b hab
    apply hinj
    rw [← hD, ← hD, hab]
  have h₂ : Function.Surjective D := by
    intro h
    have hs : (h : A) ∈ Set.range (variation J) := by rw [hr]; exact h.property
    obtain ⟨e, he⟩ := hs
    exact ⟨e, Subtype.ext (by rw [hD, he])⟩
  let L : E ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr h₁) (LinearMap.range_eq_top.mpr h₂)
  have hcont : Continuous Φ := ((smooth_pull J (n := 1)).continuous).subtype_mk hm
  have hd : HasStrictFDerivAt Φ (L : E →L[ℝ] H) 0 := by
    exact HasStrictFDerivAt.of_comp_of_isEmbedding hcont.continuousAt
      H.subtypeL.hasStrictFDerivAt Topology.IsEmbedding.subtypeVal
      ((smooth_pull J (n := 1)).hasStrictFDerivAt one_ne_zero)
      (Filter.EventuallyEq.rfl)
  obtain ⟨ε, hε, C, hC, U, hU, g, hg, hu⟩ := local_uniformization hd
  refine ⟨ε, hε, C, hC, U, hU, ?_⟩
  intro h hh hdist
  let y : H := ⟨h, hh⟩
  have hnorm : ‖y - Φ 0‖ = ‖h - (J.u ⬝ᵥ J.v)‖ := by
    change ‖h - pull J 0‖ = _
    rw [pull_zero]
  obtain ⟨hg₁, hg₂, hg₃⟩ := hg y (by rwa [hnorm])
  rw [hnorm] at hg₃
  exact ⟨g y, hg₁, congrArg Subtype.val hg₂, hg₃, fun e he heq =>
    hu e he _ hg₁ (by rw [hg₂]; exact Subtype.ext heq)⟩

end

end NullPenrose.Uniformization.GeometricPullback
