module

public import NullPenrose.Characteristic.QuasilinearLimitPartials

/-!
# Smooth compactness for the quasilinear grid scheme

Time differentiation is recovered from the equation. Simultaneous
induction over the entire spatial jet raises spacetime regularity
without assuming any uniform bounds on higher time derivatives.
The limit satisfies the first-order system with the original
periods and remains zero on each common zero slice.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Limit

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : MatrixField F} {f : Point × F × V → F} {v : Point → V} {a b δ : ℝ}

variable {U W : Arrays F} {g : List Axis → Point → F}

def derivatives (g : List Axis → Point → F) (w : List Axis) (ψ : Point → F) :
    Direction → Point → F
  | none => ψ
  | some j => g (j::w)

theorem Converges.partials (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (w : List Axis) {ψ : Point → F} (hψ : Composite g ψ) (ht : timeD a b (g w) ψ) :
    Partials a b (g w) (derivatives g w ψ) := by
  constructor
  · rintro (_|j)
    · exact hψ.continuous (L.basic H)
    · exact L.basic H _
  rintro (_|j) ⟨t,x⟩ hp
  · have hh := ht t hp.1 x
    rw [← add_zero t] at hh
    simpa [unit,derivatives] using hh.comp_const_add t 0
  simpa [unit,derivatives] using L.spatial H w (Ioo_subset_Icc_self hp.1) x j

theorem Converges.regular (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (m : ℕ) (w : List Axis) : ContDiffOn ℝ m (g w) (slab a b) := by
  induction m generalizing w with
  | zero => simpa using L.basic H w
  | succ m ih =>
    obtain ⟨ψ,hψ,ht⟩ := L.evolution H w
    apply (L.partials H w hψ ht).regular (n := m)
    rintro (_|j)
    · exact hψ.regular ih
    · exact ih _

theorem Converges.deriv (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    {p : Point} (hp : p ∈ slab a b) :
    fderiv ℝ (g []) p (1,0) = field A f v g p ∧
      ∀ j : Axis, fderiv ℝ (g []) p (0,axis j) = g [j] p := by
  have h := L.partials H [] (field_composite H.coefficients g) (fun _ ht x => L.time H x ht)
  rw [(h.deriv hp).fderiv]
  exact ⟨differential_unit _ _ none,fun j => differential_unit _ _ (some j)⟩

theorem Converges.solution (L : Converges a b U g) (H : Scheme A f v a b δ U W) :
    Solution A f v a b δ (g []) := by
  refine ⟨L.zero (left_mem_Icc.mpr H.interval.le) H.initial,L.continuous H [],?_,
    L.periodic [],?_,?_,?_,?_⟩
  · intro p hp
    have hs : ContDiffOn ℝ ∞ (g []) (slab a b) :=
      contDiffOn_infty.mpr fun n => L.regular H n []
    exact hs.contDiffAt ((slab_open _ _).mem_nhds hp)
  · intro p hp
    obtain ⟨ht,hx⟩ := L.deriv H hp
    rw [ht]
    simp only [field,← hx,axis]
  · exact fun p hp => (L.bounds H p.2 hp.1).1
  · intro p hp
    rw [(L.deriv H hp).1]
    exact (L.bounds H p.2 (Ioo_subset_Icc_self hp.1)).2.1
  · intro p hp j
    change ‖fderiv ℝ (g []) p (0,axis j)‖ ≤ δ
    rw [(L.deriv H hp).2]
    exact (L.bounds H p.2 (Ioo_subset_Icc_self hp.1)).2.2 j

end Limit

/-- Consistency and smooth compactness for the periodic central-difference
scheme. The bounds on all jets include those of the prescribed time
derivative. No uniform bounds on further time derivatives are required. -/
theorem compactness (F V : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : Compactness F V := by
  intro A f v a b δ ha hδ h U W hz hd he hk hs
  have H : Limit.Scheme A f v a b δ U W := ⟨ha,hδ,h,hz,hd,he,hk,hs⟩
  obtain ⟨g,L⟩ := H.extract_all
  exact ⟨g [],L.solution H,fun _ ht hu => L.zero ht hu⟩

end NullPenrose.Characteristic.Quasilinear
