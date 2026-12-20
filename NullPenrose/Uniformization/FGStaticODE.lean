module

public import Mathlib.Analysis.ODE.ExistUnique
public import NullPenrose.Uniformization.FGMetric

/-!
# A regular FG chart for the Reissner–Nordström–AdS exterior

Construct the compact radius q = rz/L and the static null time by a
nonsingular autonomous system based at conformal infinity. The positive
square root D satisfies D² = z² F(Lq/z), where F is the static potential.
The rationalized ODE avoids a division by z at the initial point. Here β = Q²/L² is zero for the
uncharged specialization.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
namespace Static

/-- The positive branch of the rescaled static lapse. -/
def lapse (γ z q : ℝ) (β : ℝ := 0) : ℝ := Real.sqrt (q ^ 2 + z ^ 2 - γ * z ^ 3 / q + β * z ^ 4 / q^2)

/-- The radial velocity after rationalizing the defining-function equation. -/
def speed (γ z q : ℝ) (β : ℝ := 0) : ℝ :=
  (-z + γ * z ^ 2 / q - β * z ^ 3 / q^2) / (q + lapse γ z q β)

@[simp] lemma lapse_zero (γ β : ℝ) : lapse γ 0 1 β = 1 := by simp [lapse]

structure Solution (γ : ℝ) (β : ℝ := 0) where
  q : ℝ → ℝ
  time : ℝ → ℝ
  q₀ : q 0 = 1
  time₀ : time 0 = 0
  smooth : ContDiffAt ℝ ∞ q 0
  regular : ContDiffAt ℝ ∞ time 0
  ode : ∀ᶠ z in 𝓝 0, HasDerivAt q (speed γ z (q z) β) z ∧
    HasDerivAt time (lapse γ z (q z) β)⁻¹ z

private lemma smooth_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {y : ℝ → E} {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ))
    (hv : ContDiffAt ℝ ∞ V (y 0)) (hy : ∀ z ∈ I, HasDerivAt y (V (y z)) z) :
    ContDiffAt ℝ ∞ y 0 := by
  rw [contDiffAt_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨I, hI, fun z hz => (hy z hz).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun z => ContinuousLinearMap.toSpanSingleton ℝ (V (y z)),
      ⟨I, hI, fun z hz => (hy z hz).hasFDerivAt⟩, ?_⟩
    exact (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight
      ((contDiffAt_infty.mp hv n).comp 0 ih)

private abbrev State := ℝ × ℝ × ℝ
private def flow (γ β : ℝ) (x : State) : State :=
  (1, speed γ x.1 x.2.1 β, (lapse γ x.1 x.2.1 β)⁻¹)

private lemma smooth_flow (γ β : ℝ) : ContDiffAt ℝ ∞ (flow γ β) (0,1,0) := by
  have h : ContDiffAt ℝ ∞ (fun x : State => lapse γ x.1 x.2.1 β) (0,1,0) := by
    unfold lapse
    apply ContDiffAt.sqrt
    · fun_prop (disch := norm_num)
    · simp
  unfold flow speed
  refine contDiffAt_const.prodMk (ContDiffAt.prodMk ?_ ?_)
  · apply ContDiffAt.div
    · fun_prop (disch := norm_num)
    · exact (by fun_prop : ContDiffAt ℝ ∞ (fun x : State => x.2.1) (0,1,0)).add h
    · norm_num
  · exact h.inv (by simp)

/-- Local existence and smoothness hold for every mass and charge. -/
theorem solution (γ : ℝ) (β : ℝ := 0) : Nonempty (Solution γ β) := by
  obtain ⟨y, h₀, ε, hε, hy⟩ :=
    ((smooth_flow γ β).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let I := Ioo (0 - ε) (0 + ε)
  have hi : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have hI : I ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds hi
  have hs := smooth_curve hI (by rw [h₀]; exact smooth_flow γ β) hy
  have id' : ∀ z ∈ I, HasDerivAt (fun t => (y t).1) 1 z := by
    intro z hz
    exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt z (hy z hz)
  have idz : EqOn (fun t => (y t).1) id I :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun z hz => (id' z hz).differentiableAt.differentiableWithinAt)
      (differentiable_id.differentiableOn)
      (fun z hz => (id' z hz).deriv.trans (hasDerivAt_id z).deriv.symm) hi (by simp [h₀])
  refine ⟨fun t => (y t).2.1, fun t => (y t).2.2, by simp [h₀], by simp [h₀],
    hs.snd.fst, hs.snd.snd, ?_⟩
  filter_upwards [hI] with z hz
  have h : HasDerivAt (fun t => (y t).2)
      (speed γ (y z).1 (y z).2.1 β, (lapse γ (y z).1 (y z).2.1 β)⁻¹) z :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt z (hy z hz)
  rw [show (y z).1 = z from idz hz] at h
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z h,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z h⟩

namespace Solution

variable {γ β : ℝ} (U : Solution γ β)

def D (z : ℝ) : ℝ := lapse γ z (U.q z) β

@[simp] lemma D₀ : U.D 0 = 1 := by simp [D, U.q₀]

lemma D_smooth : ContDiffAt ℝ ∞ U.D 0 := by
  unfold D lapse
  apply ContDiffAt.sqrt
  · have h := U.smooth
    fun_prop (disch := simp [U.q₀])
  · simp [U.q₀]

lemma valid : ∀ᶠ z in 𝓝 0, 0 < U.q z ∧ 0 < U.D z ∧
    U.D z ^ 2 = U.q z ^ 2 + z ^ 2 - γ * z ^ 3 / U.q z + β * z ^ 4 / U.q z^2 := by
  have qpos := U.smooth.continuousAt.eventually (lt_mem_nhds (by simp [U.q₀] : 0 < U.q 0))
  have dpos := U.D_smooth.continuousAt.eventually (lt_mem_nhds (by simp : 0 < U.D 0))
  filter_upwards [qpos, dpos] with z hq hd
  refine ⟨hq, hd, ?_⟩
  unfold D lapse at hd ⊢
  exact Real.sq_sqrt (Real.sqrt_pos.mp hd).le

lemma evolution : ∀ᶠ z in 𝓝 0, z * deriv U.q z - U.q z = -U.D z := by
  filter_upwards [U.valid, U.ode] with z hv hy
  obtain ⟨hq, hd, hw⟩ := hv
  rw [hy.1.deriv]
  change z * ((-z + γ * z ^ 2 / U.q z - β * z ^ 3 / U.q z^2) / (U.q z + U.D z)) - U.q z = -U.D z
  have hn := (add_pos hq hd).ne'
  rw [mul_div_assoc', sub_eq_iff_eq_add, div_eq_iff hn]
  field_simp at hw ⊢
  linear_combination hw

end Solution

end Static

end NullPenrose.Uniformization.FG
end
