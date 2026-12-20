module

public import NullPenrose.Characteristic.QuasilinearLocalBox

/-!
# Angular weight for a characteristic rectangle

The square of a polynomial profile has gradient bounded by a constant
times its square root. The profile vanishes on every angular face.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Propagation Goursat Goursat.Chart

namespace Rect

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : Point → F} {B : Point → Space} {C : Point → Coeff}
  {p : Point} {ε V r b t : ℝ} {x : Plane}

def profile (x : Plane) (r : ℝ) (y : Plane) : ℝ :=
  ∏ i, (r^2 - (y i - x i)^2)

theorem regular_profile (x : Plane) (r : ℝ) : ContDiff ℝ 1 (profile x r) := by
  unfold profile
  fun_prop

theorem profile_pos {y : Plane} (hr : 0 < r) (hy : y ∈ ball x r) :
    0 < profile x r y := by
  apply Finset.prod_pos
  intro i _
  have h := (dist_pi_lt_iff hr).mp hy i
  rw [Real.dist_eq] at h
  exact sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos hr]))

theorem profile_edge {y : Plane} (i : Fin 2) (he : y i = x i - r ∨ y i = x i + r) :
    profile x r y = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases he with h | h <;> rw [h] <;> ring

theorem profile_interior {y : Plane} (hr : 0 < r)
    (hy : y ∈ closedBall x r) (hp : profile x r y ≠ 0) : y ∈ ball x r := by
  rw [mem_ball,dist_pi_lt_iff hr]
  intro i
  have h := (dist_pi_le_iff hr.le).mp hy i
  refine h.lt_of_ne fun he => hp (profile_edge i ?_)
  rw [Real.dist_eq, abs_eq hr.le] at he
  rcases he with he | he
  · exact Or.inr (by linarith)
  exact Or.inl (by linarith)

theorem profile_min (x : Plane) (hr : 0 < r) :
    ∃ m : ℝ, 0 < m ∧ ∀ y ∈ closedBall x (r/2), m ≤ profile x r y := by
  obtain ⟨y,hy,h⟩ := (isCompact_closedBall x (r/2)).exists_isMinOn
    ⟨x,mem_closedBall_self (half_pos hr).le⟩ (regular_profile x r).continuous.continuousOn
  exact ⟨_,profile_pos hr (closedBall_subset_ball (half_lt_self hr) hy),fun _ hy' => h hy'⟩

def gradient (x : Plane) (r : ℝ) (p : Point) (i : Fin 2) : ℝ :=
  fderiv ℝ (profile x r) (ang p) (Pi.single i 1)

theorem continuous_gradient (x : Plane) (r : ℝ) : Continuous (gradient x r) := by
  refine continuous_pi fun i => ?_
  exact (((regular_profile x r).continuous_fderiv one_ne_zero).comp
    ang.continuous).clm_apply continuous_const

theorem angular_derivative (x : Plane) (r : ℝ) (p v : Point) :
    fderiv ℝ (profile x r ∘ ang) p v = ∑ i, gradient x r p i * v.2 i.succ := by
  rw [fderiv_comp _ ((regular_profile x r).differentiable one_ne_zero _) ang.differentiableAt,
    ang.fderiv, ContinuousLinearMap.comp_apply]
  have he : ang v = ∑ i : Fin 2, v.2 i.succ • (Pi.single i (1 : ℝ) : Plane) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

def amplitude (ρ D : ℝ) (p : Point) := ρ * discount D p

def shape (x : Plane) (r ρ D : ℝ) (p : Point) : ℝ :=
  amplitude ρ D p * profile x r (ang p)^2 - (p.1 - p.2 0)

def slope (τ χ : ℝ) (g : Plane) : Space :=
  Fin.cons 1 (fun i => 2 * τ * χ * g i)

@[simp] theorem slope_zero (τ χ : ℝ) (g : Plane) : slope τ χ g 0 = 1 := Fin.cons_zero _ _

@[simp] theorem slope_succ (τ χ : ℝ) (g : Plane) (i : Fin 2) :
    slope τ χ g i.succ = 2 * τ * χ * g i := Fin.cons_succ _ _ _

theorem regular_amplitude (ρ D : ℝ) : ContDiff ℝ 1 (amplitude ρ D) :=
  contDiff_const.mul (regular_discount D)

theorem regular_shape (x : Plane) (r ρ D : ℝ) : ContDiff ℝ 1 (shape x r ρ D) :=
  ((regular_amplitude ρ D).mul
    (((regular_profile x r).comp ang.contDiff).pow 2)).sub (contDiff_fst.sub longitudinal.contDiff)

theorem shape_derivative (x : Plane) (r ρ D : ℝ) (p v : Point) :
    fderiv ℝ (shape x r ρ D) p v =
      -(1 + D * (amplitude ρ D p * profile x r (ang p)^2)) * v.1 +
        ∑ i, slope (amplitude ρ D p) (profile x r (ang p)) (gradient x r p) i * v.2 i := by
  let g := profile x r ∘ ang
  have hg : DifferentiableAt ℝ g p :=
    ((regular_profile x r).comp ang.contDiff).differentiable one_ne_zero p
  have ha := (regular_amplitude ρ D).differentiable one_ne_zero p
  have h : shape x r ρ D = (amplitude ρ D * g^2) - ((Prod.fst : Point → ℝ) - (longitudinal : Point → ℝ)) := rfl
  rw [h, fderiv_sub (ha.mul (hg.pow 2)) (differentiableAt_fst.sub longitudinal.differentiableAt),
    fderiv_mul ha (hg.pow 2),fderiv_pow 2 hg,
    fderiv_sub differentiableAt_fst longitudinal.differentiableAt, fderiv_fst,
    longitudinal.fderiv,sub_apply,add_apply,sub_apply,
    smul_apply,smul_apply,smul_apply,Fin.sum_univ_succ (n := 2)]
  rw [show fderiv ℝ (amplitude ρ D) p v = ρ * (-D * discount D p * v.1) by
    unfold amplitude
    rw [fderiv_const_mul ((regular_discount D).differentiable one_ne_zero _),
      smul_apply, smul_eq_mul, derivative_discount]]
  rw [show fderiv ℝ g p v = _ from angular_derivative x r p v]
  simp only [Pi.pow_apply, g, Function.comp_apply, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, show ContinuousLinearMap.fst ℝ ℝ Space v = v.1 from rfl,
    longitudinal_apply, slope_zero, slope_succ, amplitude]
  simp_rw [mul_assoc (2 * _ * _) (gradient x r p _) _, ← Finset.mul_sum]
  ring

end Rect

end Wave

end NullPenrose.Characteristic.Quasilinear
