module

public import NullPenrose.Characteristic.QuasilinearGrowth
public import NullPenrose.Characteristic.QuasilinearSobolev

/-!
# Grid bounds on an interval with controlled lower derivatives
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
variable {N : ℕ} [NeZero N]

variable {k l : ℕ} {R X s : ℝ} {u : Grid N → F} {U : ℝ → Grid N → F}

theorem MeanBound.sup (h : MeanBound k u X) (hl : l+3 ≤ k) :
    SupBound l u (8*X) := by
  intro w hw
  refine sobolev (u := jet w u) (B := X) ?_
  intro r hr
  rw [← jet_append]
  apply h
  rw [List.length_append]
  omega

structure Evolves (A : MatrixField F) (f : Point × F × V → F)
    (v : Point → V) (a s : ℝ) (U : ℝ → Grid N → F) : Prop where
  initial : U a = 0
  equation : ∀ t ∈ Icc a s, HasDerivAt U (rhs A f v t (U t)) t

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem Evolves.restrict (h : Evolves A f v a s U) (ht : t ≤ s) : Evolves A f v a t U :=
  ⟨h.initial,fun _ hx => h.equation _ (Icc_subset_Icc_right ht hx)⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem Evolves.continuous (h : Evolves A f v a s U) : ContinuousOn U (Icc a s) :=
  fun _ hx => (h.equation _ hx).continuousAt.continuousWithinAt

variable [FiniteDimensional ℝ F]

namespace Control

variable (L : Control A f S a b ρ R k)

include L

theorem rate (ht : t ∈ Icc a b) (hu : ∀ i, ‖u i‖ ≤ ρ) (hl : SupBound (k-4) u R)
    (hv : SupBound k (data N v t) ε) (he : ε ≤ R) :
    energyRate k S t u (rhs A f v t u) ≤ L.constant * (energy k S t u + ε^2) := by
  have hk := L.order
  have hc := L.lower_sample ht hu
  have hm := energy_bound L.positive hc k
  have hh := L.estimates N t ht u v _ ε ⟨hl,hm.sup (by omega),hm⟩ hv he
  exact (hh.energy_rate L.system L.metric ht hu).trans
    (L.growth_rhs (energy_nonneg L.positive hc k))

theorem mean (hs : s ∈ Icc a b) (hU : Evolves A f v a s U)
    (hu : ∀ t ∈ Icc a s, ∀ i, ‖U t i‖ ≤ ρ)
    (hl : ∀ t ∈ Icc a s, SupBound (k-4) (U t) R)
    (hv : ∀ t ∈ Icc a s, SupBound k (data N v t) ε) (he : ε ≤ R) :
    MeanBound k (U s) (L.growth*ε) := by
  have ht : s ∈ Icc a s := right_mem_Icc.mpr hs.1
  have hε := (hv s ht).nonneg
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hb : energy k S s (U s) ≤ exp (L.constant*(b-a))*ε^2 :=
    exponential_bound (E := fun t => energy k S t (U t))
      (D := fun t => energyRate k S t (U t) (rhs A f v t (U t))) hs L.constant_nonneg
      (by rw [hU.initial]; exact energy_zero k S a)
      (fun t ht => L.system.energy_deriv (hsub ht) (hU.equation t ht) (hu t ht) k)
      (fun t ht => L.rate (hsub ht) (hu t ht) (hl t ht) (hv t ht) he)
  have hm := energy_bound L.positive (L.lower_sample hs (hu s ht)) k
  refine hm.weaken le_rfl ((sqrt_le_sqrt
    (div_le_div_of_nonneg_right hb L.positive.le)).trans_eq ?_)
  rw [mul_div_right_comm,sqrt_mul (div_nonneg (exp_pos _).le L.positive.le),sqrt_sq hε]
  rfl

theorem pointwise (hs : s ∈ Icc a b) (hU : Evolves A f v a s U)
    (hu : ∀ t ∈ Icc a s, ∀ i, ‖U t i‖ ≤ ρ)
    (hl : ∀ t ∈ Icc a s, SupBound (k-4) (U t) R)
    (hv : ∀ t ∈ Icc a s, SupBound k (data N v t) ε) (he : ε ≤ R) :
    SupBound (k-3) (U s) (8*(L.growth*ε)) := by
  have hk := L.order
  exact (L.mean hs hU hu hl hv he).sup (by omega)

theorem time_bound (hs : s ∈ Icc a b) (hU : Evolves A f v a s U)
    (hu : ∀ t ∈ Icc a s, ∀ i, ‖U t i‖ ≤ ρ)
    (hl : ∀ t ∈ Icc a s, SupBound (k-4) (U t) R)
    (hv : ∀ t ∈ Icc a s, SupBound k (data N v t) ε) (he : ε ≤ R) (i : Grid N) :
    ‖rhs A f v s (U s) i‖ ≤ 4*L.C*(8*(L.growth*ε)+ε) := by
  have hk := L.order
  have ht := right_mem_Icc.mpr hs.1
  have hm := L.mean hs hU hu hl hv he
  have hh := L.estimates N s hs (U s) v _ ε ⟨hl s ht,hm.sup (by omega),hm⟩ (hv s ht) he
  exact hh.velocity_small L.system hs i

end Control

end NullPenrose.Characteristic.Quasilinear
