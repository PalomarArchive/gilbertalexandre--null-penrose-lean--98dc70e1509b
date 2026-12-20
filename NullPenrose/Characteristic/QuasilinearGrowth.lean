module

public import NullPenrose.Characteristic.QuasilinearRate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential control on a fixed interval
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff


theorem exponential_bound {a b s c ε : ℝ} {E D : ℝ → ℝ}
    (hs : s ∈ Icc a b) (hc : 0 ≤ c) (ha : E a = 0)
    (hd : ∀ t ∈ Icc a s, HasDerivAt E (D t) t)
    (he : ∀ t ∈ Icc a s, D t ≤ c * (E t + ε^2)) :
    E s ≤ exp (c*(b-a)) * ε^2 := by
  let F := fun t => (E t + ε^2) * exp (-(c*(t-a)))
  let G := fun t => (D t - c * (E t + ε^2)) * exp (-(c*(t-a)))
  have hg (t) (ht : t ∈ Icc a s) : HasDerivAt F (G t) t := by
    refine (((hd t ht).add_const (ε^2)).mul
      (((((hasDerivAt_id' t).sub_const a).const_mul c).neg).exp)).congr_deriv ?_
    simp only [Pi.neg_apply,G]
    ring
  have hanti : AntitoneOn F (Icc a s) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := G) (convex_Icc _ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he _ (interior_subset ht)))
        (exp_pos _).le)
  have hm := hanti (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1
  simp only [F,sub_self,mul_zero,exp_zero,div_one,ha,zero_add,exp_neg,← div_eq_mul_inv] at hm
  have h' := (div_le_iff₀ (exp_pos _)).mp hm
  refine ((le_add_of_nonneg_right (sq_nonneg _)).trans h').trans ?_
  rw [mul_comm (ε^2)]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) hc)) (sq_nonneg _)

universe u

variable {F V : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {A : MatrixField F} {f : Point × F × V → F} {S : Point × F → Bilinear F}
variable {a b ρ δ ε t : ℝ} {v : Point → V}
variable {N : ℕ} [NeZero N]
variable {k : ℕ} {R X : ℝ}

/-- All constants here are uniform across grid sizes. Four derivatives
below the energy order suffice for each product in the commutator. -/
structure Control (A : MatrixField F) (f : Point × F × V → F)
    (S : Point × F → Bilinear F) (a b ρ R : ℝ) (k : ℕ) where
  order : 8 ≤ k
  system : System A f S a b ρ
  bound : 0 ≤ R
  μ : ℝ
  positive : 0 < μ
  lower : ∀ p : Point, p.1 ∈ Icc a b → ‖p.2‖ ≤ 1 →
    ∀ y, ‖y‖ ≤ ρ → ∀ x, μ * ‖x‖^2 ≤ S (p,y) x x
  M : ℝ
  metric : MetricBounds A S a b R M
  C : ℝ
  pos : 0 < C
  estimates : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, ∀ (w : Grid N → F) (v : Point → V) (X ε : ℝ),
    State k (k-4) w R X → SupBound k (data N v t) ε → ε ≤ R →
    Bounds A f v t w C R X ε k (k-4)

theorem System.control [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] (h : System A f S a b ρ)
    (hk : 8 ≤ k) (hR : 0 ≤ R) : Nonempty (Control A f S a b ρ R k) := by
  obtain ⟨μ,hμ,hc⟩ := h.coercive
  obtain ⟨M,hm⟩ := h.metric_bounds R
  obtain ⟨C,hC,he⟩ := h.bounds k (k-4) (by omega) (by omega) (by omega) R
  exact ⟨⟨hk,h,hR,μ,hμ,hc,M,hm,C,hC,he⟩⟩

namespace Control

variable (L : Control A f S a b ρ R k)

def constant : ℝ :=
  ((words k).card * rateCost k L.C R L.M) * (1+L.μ⁻¹)

def growth : ℝ := √(exp (L.constant*(b-a)) / L.μ)

theorem constant_nonneg : 0 ≤ L.constant :=
  mul_nonneg (mul_nonneg (by positivity)
    (rateCost_nonneg _ L.pos.le L.bound L.metric.pos.le))
    (add_nonneg zero_le_one (inv_nonneg.mpr L.positive.le))

theorem growth_pos : 0 < L.growth := sqrt_pos.mpr (div_pos (exp_pos _) L.positive)

variable {u : Grid N → F}

theorem lower_sample (ht : t ∈ Icc a b) (hu : ∀ i, ‖u i‖ ≤ ρ) (i : Grid N) (x : F) :
    L.μ * ‖x‖^2 ≤ sample S t u i x x :=
  L.lower (t,gridPoint i) ht (gridPoint_norm i) _ (hu i) x

theorem growth_rhs {E : ℝ} (he : 0 ≤ E) :
    (words k).card * rateCost k L.C R L.M * ((√(E/L.μ))^2+ε^2) ≤
      L.constant * (E+ε^2) := by
  rw [sq_sqrt (div_nonneg he L.positive.le),constant,mul_assoc _ (1+L.μ⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by positivity) (rateCost_nonneg _ L.pos.le L.bound L.metric.pos.le))
  rw [div_eq_mul_inv]
  linarith [mul_nonneg (inv_nonneg.mpr L.positive.le) (sq_nonneg ε)]

end Control

end NullPenrose.Characteristic.Quasilinear
