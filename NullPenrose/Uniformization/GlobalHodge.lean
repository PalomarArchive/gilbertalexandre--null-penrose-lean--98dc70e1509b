module

public import NullPenrose.Uniformization.GlobalStokes

/-!
# The coefficient-dependent Hodge system on the two-sphere

The exact gradient and the rotated residual are both closed. This
solves the inhomogeneous first-order system for arbitrary positive
smooth matrix coefficients, with no closeness condition.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Matrix

def Realizes (X : V3 → V3) (u : Vec) : Prop :=
  ∀ᵐ x ∂skyMeasure, ofLpL (u x) = X (pt x)

lemma represents_sampled {X : V3 → V3} (hX : Continuous X) :
    Realizes X (sampled X hX identity.R) := by
  filter_upwards [sampled_apply hX identity.R] with x hx
  rw [hx]
  rfl

lemma represents_exact (φ : Smooth) : Realizes (slope φ) (exactForm φ) :=
  represents_sampled (slope_cont _)

namespace Realizes

variable {X Y : V3 → V3} {u v : Vec}

lemma pairing (hu : Realizes X u) (hv : Realizes Y v) :
    ⟪u,v⟫ = ∫ x, X (pt x) ⬝ᵥ Y (pt x) ∂skyMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu,hv] with x hx hy
  rw [← dotE_eq_inner,← hx,← hy]
  rfl

lemma difference (hu : Realizes X u) (hv : Realizes Y v) :
    Realizes (fun x => X x - Y x) (u-v) := by
  filter_upwards [hu,hv,Lp.coeFn_sub u v] with x hx hy hz
  rw [hz, Pi.sub_apply, map_sub,hx,hy]

lemma multiply (hu : Realizes X u) {A : V3 → End3} (ha : Continuous A) :
    Realizes (fun x => A x (X x)) (mult (resample A ha identity.R) u) := by
  filter_upwards [hu,mult_apply (resample A ha identity.R) u] with x hx hy
  rw [hy,liftOp_apply,ofLpL_lift,hx]
  rfl

end Realizes


lemma exact_tangent {X : V3 → V3} {u : Vec} (hX : Continuous X) (hu : Realizes X u)
    (he : u ∈ exactSpace) : TangentForm X := by
  let n (x : V3) := (X x ⬝ᵥ x) • x
  have hn : Continuous n := (hX.dotProduct continuous_id).smul continuous_id
  let v := sampled n hn identity.R
  have hz : ⟪v,u⟫ = 0 := by
    apply exact_ext he
    intro φ
    rw [(represents_sampled hn).pairing (represents_exact φ)]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    exact .of_forall fun x => by
      simp only [n,smul_dotProduct,dotProduct_comm (pt x),slope_tangent,smul_zero]
  rw [(represents_sampled hn).pairing hu] at hz
  have h₀ : ∫ x, (X (pt x) ⬝ᵥ pt x)^2 ∂skyMeasure = 0 := by
    refine (integral_congr_ae ?_).trans hz
    exact .of_forall fun x => by
      simp only [n,smul_dotProduct,dotProduct_comm (pt x),smul_eq_mul,sq]
  have hv := eq_zero_of_integral_sq ((hX.comp continuous_pt).dotProduct continuous_pt) h₀
  intro x hx
  let y : Sph := ⟨CK.lift x, mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one hx)⟩
  exact hv y

lemma exact_closed {X : V3 → V3} {u : Vec} (hX : ContDiff ℝ 1 X) (hu : Realizes X u)
    (he : u ∈ exactSpace) : ClosedForm X := by
  refine closed_of_tests hX (exact_tangent hX.continuous hu he) fun φ => ?_
  have hs := represents_sampled (spin_smooth φ).continuous
  rw [← hs.pairing hu]
  apply exact_ext he
  intro ψ
  rw [hs.pairing (represents_exact ψ)]
  exact exact_spin φ ψ

lemma spin_pair (φ : Smooth) (x u : V3) (hx : x ⬝ᵥ x = 1) :
    spin φ x ⬝ᵥ (x ⨯₃ u) = slope φ x ⬝ᵥ u := by
  rw [spin,slope,project_apply,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [cross_dot_cross,hx,one_mul,dotProduct_comm x (Characteristic.grad φ.val x)]
  ring

lemma coexact_closed {X : V3 → V3} {u : Vec} (hX : ContDiff ℝ 1 X) (hu : Realizes X u)
    (he : ∀ φ : Smooth, ⟪u,exactForm φ⟫ = 0) :
    ClosedForm (fun x => x ⨯₃ X x) := by
  refine closed_of_tests (contDiff_cross_field (k := 1) hX)
    (fun _ _ => cross_self_dot _ _) fun φ => ?_
  have h := he φ
  rw [real_inner_comm,(represents_exact φ).pairing hu] at h
  refine (integral_congr_ae ?_).trans h
  exact .of_forall fun x => spin_pair _ _ _ (pt_dot_self x)

/-- Variable-coefficient Hodge equation on S². Put `J v = x × v`.
The exact part `X` and the conjugate `J(AX−b)` are both closed. -/
theorem hodge {A : V3 → End3} {b : V3 → V3} {k : ℕ} (hk : 1 ≤ k)
    (ha : ContDiff ℝ (k+2 : ℕ) A) (hb : ContDiff ℝ (k+2 : ℕ) b)
    (hp : ∀ x, x ⬝ᵥ x = 1 → ∀ u : V3, u ≠ 0 → 0 < A x u ⬝ᵥ u) :
    ∃ X : V3 → V3, ContDiff ℝ k X ∧ TangentForm X ∧ ClosedForm X ∧
      ClosedForm (fun x => x ⨯₃ (A x (X x) - b x)) := by
  let M := resample A ha.continuous identity.R
  have hm : Positive M := fun x => hp (pt x) (pt_dot_self x)
  let B := sampled b hb.continuous identity.R
  let u := solution exactSpace M B
  obtain ⟨X,hX,he⟩ := solution_regular exact_stable ha hb hm
  have h : Realizes X u := he
  have h₁ : ContDiff ℝ 1 X := hX.of_le (by exact_mod_cast hk)
  have hc : ContDiff ℝ 1 (fun x => A x (X x) - b x) :=
    ((ha.of_le (by exact_mod_cast (show 1 ≤ k+2 by omega))).clm_apply h₁).sub
      (hb.of_le (by exact_mod_cast (show 1 ≤ k+2 by omega)))
  refine ⟨X,hX,exact_tangent hX.continuous h u.property,exact_closed h₁ h u.property,
    coexact_closed hc ((h.multiply ha.continuous).difference
      (represents_sampled hb.continuous)) (fun φ => ?_)⟩
  rw [inner_sub_left,sub_eq_zero]
  exact (solution_iff exactSpace hm).mp (rfl : solution exactSpace M B = u)
    ⟨_,exact_mem φ⟩

end

end NullPenrose.Uniformization.Global
