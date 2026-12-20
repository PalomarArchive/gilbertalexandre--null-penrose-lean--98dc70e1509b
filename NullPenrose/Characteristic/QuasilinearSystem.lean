module

public import NullPenrose.Characteristic.QuasilinearForcing

/-!
# Smooth symmetrizable systems about a background solution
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

abbrev Bilinear (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  F →L[ℝ] F →L[ℝ] ℝ

/-- Subtract the background solution before forming this system. The
matrix S symmetrizes the three spatial operators on a fixed ball. -/
structure System (A : MatrixField F) (f : Point × F × V → F)
    (S : Point × F → Bilinear F) (a b ρ : ℝ) : Prop where
  time : a < b
  radius : 0 < ρ
  matrix : ∀ j, PeriodicField (A j)
  source : PeriodicField f
  weight : PeriodicField S
  zero : ∀ p : Point, p.1 ∈ Icc a b → f (p,0,0) = 0
  symmetric : ∀ p : Point, p.1 ∈ Icc a b → ∀ y, ‖y‖ ≤ ρ →
    ∀ x z, S (p,y) x z = S (p,y) z x
  positive : ∀ p : Point, p.1 ∈ Icc a b → ∀ y, ‖y‖ ≤ ρ →
    ∀ x, x ≠ 0 → 0 < S (p,y) x x
  principal : ∀ p : Point, p.1 ∈ Icc a b → ∀ y, ‖y‖ ≤ ρ →
    ∀ j x z, S (p,y) (A j (p,y) x) z = S (p,y) (A j (p,y) z) x

/-- Stability on a fixed time interval for small smooth forcing.
The initial solution vanishes throughout any initial interval on
which the forcing does. -/
def Stable (A : MatrixField F) (f : Point × F × V → F) (a b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ v : Point → V, ContDiff ℝ ∞ v →
    (∀ p z, v (translate p z) = v p) → Small 8 v a b ε →
    ∃ u : Point → F, Solution A f v a b δ u ∧
      ∀ t ∈ Icc a b, (∀ p : Point, p.1 ∈ Icc a t → v p = 0) → ∀ x, u (t,x) = 0

variable {A : MatrixField F} {f : Point × F × V → F} {S : Point × F → Bilinear F}
variable {a b ρ δ ε t : ℝ} {v : Point → V}
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
variable {N : ℕ} [NeZero N]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
theorem System.coefficients (h : System A f S a b ρ)
    (hv : ContDiff ℝ ∞ v) (hp : ∀ p z, v (translate p z) = v p) :
    Coefficients A f v :=
  ⟨fun j => (h.matrix j).smooth,h.source.smooth,hv,fun j => (h.matrix j).periodic,
   fun p z y w => h.source.periodic p z (y,w),hp⟩

omit [FiniteDimensional ℝ V] in
theorem System.coercive (h : System A f S a b ρ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ p : Point, p.1 ∈ Icc a b → ‖p.2‖ ≤ 1 →
      ∀ y, ‖y‖ ≤ ρ → ∀ x, μ * ‖x‖^2 ≤ S (p,y) x x := by
  let D := ((Icc a b ×ˢ closedBall (0:Space) 1) ×ˢ closedBall (0:F) ρ) ×ˢ sphere (0:F) 1
  have hc : IsCompact D := ((isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)).prod (isCompact_sphere _ _)
  let q := fun z : (Point × F) × F => S z.1 z.2 z.2
  have hq : Continuous q :=
    ((h.weight.smooth.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have hmin : ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ D, μ ≤ q z := by
    by_cases hD : D.Nonempty
    · obtain ⟨z,hz,he⟩ := hc.exists_isMinOn hD hq.continuousOn
      have hx : z.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz.2]; norm_num)
      exact ⟨q z,h.positive z.1.1 hz.1.1.1 _ (mem_closedBall_zero_iff.mp hz.1.2) _ hx,
        fun _ hy => he hy⟩
    exact ⟨1,zero_lt_one,fun z hz => (hD ⟨z,hz⟩).elim⟩
  obtain ⟨μ,hμ,hbound⟩ := hmin
  refine ⟨μ,hμ,?_⟩
  intro p hp hn y hy x
  by_cases hx : x = 0
  · simp [hx]
  have hpos := norm_pos_iff.mpr hx
  have he := hbound ((p,y),‖x‖⁻¹ • x)
    ⟨⟨⟨hp,mem_closedBall_zero_iff.mpr hn⟩,mem_closedBall_zero_iff.mpr hy⟩,
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
  simp only [q,map_smul,smul_apply,smul_eq_mul] at he
  field_simp at he
  nlinarith

end NullPenrose.Characteristic.Quasilinear
