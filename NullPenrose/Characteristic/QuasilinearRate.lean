module

public import NullPenrose.Characteristic.QuasilinearEnergy

/-!
# Energy growth independent of the spatial mesh
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

universe u

variable {F V : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {A : MatrixField F} {f : Point × F × V → F} {S : Point × F → Bilinear F}
variable {a b ρ δ ε t : ℝ} {v : Point → V}
variable [FiniteDimensional ℝ F]
variable {N : ℕ} [NeZero N]
variable {k l : ℕ} {C R X M : ℝ} {u : Grid N → F}

set_option maxSynthPendingDepth 6

structure MetricBounds (A : MatrixField F) (S : Point × F → Bilinear F)
    (a b R M : ℝ) : Prop where
  pos : 0 < M
  norm : ∀ p : Point, p.1 ∈ Icc a b → ‖p.2‖ ≤ 1 → ∀ x, ‖x‖ ≤ R → ‖S (p,x)‖ ≤ M
  differential : ∀ p : Point, p.1 ∈ Icc a b → ‖p.2‖ ≤ 1 →
    ∀ x, ‖x‖ ≤ R → ‖fderiv ℝ S (p,x)‖ ≤ M
  spatial : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, ∀ u : Grid N → F, SupBound 1 u R →
    ∀ j i, ‖diff j (sample (weighted A S j) t u) i‖ ≤ M

theorem System.metric_bounds (h : System A f S a b ρ) (R : ℝ) :
    ∃ M, MetricBounds A S a b R M := by
  obtain ⟨L,hL,hl⟩ := h.weight.bound a b R
  choose D _ hd using fun j => (h.weighted j).sample_sup a b R 1
  obtain ⟨E,_,he⟩ := axis_bound D
  obtain ⟨P,hp⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0:Space) 1) |>.prod (isCompact_closedBall (0:F) R)).exists_bound_of_continuousOn
      (h.weight.smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨max L (max P E),hL.trans_le (le_max_left _ _),?_,?_,?_⟩
  · exact fun p ht hn x hx => (hl p ht hn x hx).trans (le_max_left _ _)
  · exact fun p ht hn x hx =>
      (hp _ ⟨⟨ht,mem_closedBall_zero_iff.mpr hn⟩,mem_closedBall_zero_iff.mpr hx⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  exact fun N _ t ht y hy j i => (hd j N t ht y hy [j] le_rfl i).trans
    ((he j).trans ((le_max_right _ _).trans (le_max_right _ _)))

def rateCost (k : ℕ) (C R M : ℝ) :=
  M * (1+4*C*R) + 3*M + 16*M*tameCost k C R

theorem rateCost_nonneg (k : ℕ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    0 ≤ rateCost k C R M := by
  have := tameCost_nonneg k hC hR
  unfold rateCost
  positivity

namespace Bounds

variable (h : Bounds A f v t u C R X ε k l)
variable (hs : System A f S a b ρ) (hm : MetricBounds A S a b R M) (ht : t ∈ Icc a b)

include h hs hm ht

theorem weight_rate (i : Grid N) :
    ‖weightRate S t u (rhs A f v t u) i‖ ≤ M * (1 + 4*C*R) := by
  have h₁ := hm.differential (t,gridPoint i) ht (gridPoint_norm i) _ (h.state.low [] (Nat.zero_le _) i)
  have h₂ := h.velocity_uniform hs ht i
  refine ((fderiv ℝ S ((t,gridPoint i),u i)).le_opNorm ((1,0),rhs A f v t u i)).trans
    (mul_le_mul h₁ ?_ (norm_nonneg _) hm.pos.le)
  rw [Prod.norm_def,Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one]
  have h₃ := (norm_nonneg _).trans h₂
  exact max_le (le_add_of_nonneg_right h₃) (h₂.trans (le_add_of_nonneg_left zero_le_one))

theorem single_rate (hu : ∀ i, ‖u i‖ ≤ ρ) (s : List Axis) (hl : s.length ≤ k) :
    pairSum (weightRate S t u (rhs A f v t u)) (jet s u) (jet s u) +
      2 * pairSum (sample S t u) (jet s (rhs A f v t u)) (jet s u) ≤
      rateCost k C R M * (X^2+ε^2) := by
  let w := jet s u
  have hC := h.pos
  have hR := h.state.low.nonneg
  have hM := hm.pos
  have hX := h.state.high.nonneg
  have hr := h.state.high s hl
  have hs₁ : pairSum (weightRate S t u (rhs A f v t u)) w w ≤ M * (1+4*C*R) * X^2 := by
    refine (pairSum_le _ _ _ (h.weight_rate hs hm ht)).trans ?_
    rw [mul_assoc (M * _),← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rms_nonneg _) hr 2) (by positivity)
  have hs₂ : 2 * pairSum (sample S t u) (advect A t u w) w ≤ 3 * M * X^2 :=
    (hs.advect_bound w u ht hu
      (hm.spatial _ t ht _ (h.state.low.weaken h.orders.1 le_rfl))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rms_nonneg _) hr 2) (by positivity))
  have hweight (i) : ‖sample S t u i‖ ≤ M :=
    hm.norm (t,gridPoint i) ht (gridPoint_norm i) _ (h.state.low [] (Nat.zero_le _) i)
  have hT := tameCost_nonneg k hC.le hR
  have hres := h.residual hs ht s hl
  have hs₃ : 2 * pairSum (sample S t u) (remainder A f v t u s) w ≤
      16*M*tameCost k C R * (X^2+ε^2) := by
    have h₁ := pairSum_le _ (remainder A f v t u s) w hweight
    have h₂ := mul_le_mul_of_nonneg_left hres hM.le
    have h₃ := mul_le_mul h₂ hr (rms_nonneg w) ((mul_nonneg hM.le (rms_nonneg _)).trans h₂)
    refine (mul_le_mul_of_nonneg_left (h₁.trans h₃) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have hh : (X+ε)*X ≤ 2*(X^2+ε^2) := by nlinarith [sq_nonneg (X-ε)]
    linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*M*tameCost k C R)]
  have he : jet s (rhs A f v t u) =
      remainder A f v t u s + advect A t u w := (sub_add_cancel _ _).symm
  rw [he,pairSum_add]
  change pairSum _ w w + 2*(pairSum _ _ w + pairSum _ _ w) ≤ _
  unfold rateCost
  linarith [mul_nonneg (by positivity : 0 ≤ M*(1+4*C*R)+3*M) (sq_nonneg ε)]

theorem energy_rate (hu : ∀ i, ‖u i‖ ≤ ρ) :
    energyRate k S t u (rhs A f v t u) ≤
      (words k).card * rateCost k C R M * (X^2+ε^2) := by
  refine (Finset.sum_le_sum fun s hs' => h.single_rate hs hm ht hu s
    ((mem_words _ _).mp hs')).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

end Bounds

end NullPenrose.Characteristic.Quasilinear
