module

public import NullPenrose.Characteristic.SkyDesignAzimuth

/-!
# Equal weights from weighted heights

At each quadrature node of multiplicity `n` take the regular polygon with
`n` distinct vertices. The poles are excluded, and different rings are
disjoint. Modes of order zero reduce to real polynomials in the height.
-/

@[expose] public section

set_option autoImplicit false

namespace NullPenrose.Characteristic.SkyDesign

noncomputable section

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.SphereGreenOperator NullPenrose.Characteristic.ZonalCaps


open scoped Classical

/-- Integer-weight quadrature on the height interval. -/
structure HeightRule (N : ℕ) where
  nodes : Finset ℝ
  w : ℝ → ℕ
  valid : ∀ z ∈ nodes, z ∈ Ioo (-1 : ℝ) 1 ∧ N < w z
  positive : 0 < ∑ z ∈ nodes, w z
  moment : ∀ d : ℕ, d ≤ N → ∑ z ∈ nodes, (w z : ℝ) * z ^ d =
    (↑(∑ z ∈ nodes, w z) : ℝ) * ((∫ z in (-1:ℝ)..1, z ^ d) / 2)

namespace HeightRule

variable {N : ℕ} (R : HeightRule N)

/-- The polygon of the rule at a single node. -/
def polygon (z : ℝ) := (Finset.range (R.w z)).image (point z (R.w z))

/-- The union of the latitude polygons. -/
def vertices := R.nodes.biUnion R.polygon

lemma disjoint : (↑R.nodes : Set ℝ).PairwiseDisjoint R.polygon := by
  intro z _ y _ hne
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨j, -, he⟩ := Finset.mem_image.mp hv'
  exact hne (congrArg (fun x : V3 => x 2) he.symm)

lemma card_vertices : R.vertices.card = ∑ z ∈ R.nodes, R.w z := by
  rw [vertices, Finset.card_biUnion R.disjoint]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [polygon, Finset.card_image_of_injOn (point_inj (R.valid z hz).1 _), Finset.card_range]

lemma nonempty_vertices : R.vertices.Nonempty :=
  Finset.card_pos.mp (R.card_vertices.symm ▸ R.positive)

lemma unit_vertices (v : V3) (hv : v ∈ R.vertices) : v ⬝ᵥ v = 1 := by
  obtain ⟨z, hz, he⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
  exact point_unit (R.valid z hz).1 _ _

lemma sum_vertices {F : Type*} [AddCommMonoid F] (f : V3 → F) :
    ∑ v ∈ R.vertices, f v =
      ∑ z ∈ R.nodes, ∑ k ∈ Finset.range (R.w z), f (point z (R.w z) k) := by
  rw [vertices, Finset.sum_biUnion R.disjoint]
  exact Finset.sum_congr rfl fun z hz => Finset.sum_image (point_inj (R.valid z hz).1 _)

/-- Agreement of a finite equal-weight rule with the normalized sky mean. -/
def Exact (f : V3 → ℂ) : Prop :=
  ∑ v ∈ R.vertices, f v = (R.vertices.card : ℂ) * cmean f

lemma combine {f g h : V3 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (ef : R.Exact f) (eg : R.Exact g) (s t : ℂ)
    (he : ∀ v : V3, v ⬝ᵥ v = 1 → h v = s * f v + t * g v) : R.Exact h := by
  have es : ∑ v ∈ R.vertices, h v = ∑ v ∈ R.vertices, (s * f v + t * g v) :=
    Finset.sum_congr rfl fun v hv => he v (R.unit_vertices v hv)
  have ei : cmean h = s * cmean f + t * cmean g := by
    unfold cmean
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_angular hf).const_mul s) ((integrable_angular hg).const_mul t)]
    exact integral_congr_ae (Eventually.of_forall fun _ => he _ (nVec_dot_self _ _))
  unfold Exact at *
  rw [es, ei, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ef, eg]
  ring

lemma height_moment (d : ℕ) (hd : d ≤ N) : R.Exact (mode 0 0 d) := by
  have e : ∑ v ∈ R.vertices, (v 2) ^ d =
      (R.vertices.card : ℝ) * smean (fun v => (v 2) ^ d) := by
    have i : smean (fun v => (v 2) ^ d) = (1 / 2) * ∫ z in (-1:ℝ)..1, z ^ d :=
      zonal_mean_north (F := fun z => z ^ d) (by fun_prop)
    rw [i, R.sum_vertices, R.card_vertices]
    simp only [point_height, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [R.moment d hd]
    ring
  have h : mode 0 0 d = fun v => ((v 2 ^ d : ℝ) : ℂ) := by ext1 v; simp [mode]
  rw [Exact, h, ← Complex.ofReal_sum, e, cmean, integral_complex_ofReal, smean]
  simp

lemma east_mul_west (v : V3) (hv : v ⬝ᵥ v = 1) :
    east v * west v = 1 - (v 2 : ℂ) ^ 2 := by
  have h : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast (show (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1 from
      by simpa [dotProduct, Fin.sum_univ_three, sq] using hv)
  rw [east, west]
  linear_combination h - (v 1 : ℂ) ^ 2 * Complex.I_sq

/-- The order-zero modes reduce to powers of height through the identity
`(x+iy)(x-iy) = 1-z²` on the sphere. -/
lemma diagonal (a c : ℕ) (h : a + a + c ≤ N) : R.Exact (mode a a c) := by
  induction a generalizing c with
  | zero => exact R.height_moment c (by omega)
  | succ a ih =>
    refine R.combine (continuous_mode _ _ _) (continuous_mode _ _ _)
      (ih c (by omega)) (ih (c + 2) (by omega)) 1 (-1) fun v hv => ?_
    unfold mode
    rw [pow_succ, pow_succ, pow_add]
    linear_combination (east v ^ a * west v ^ a * (v 2 : ℂ) ^ c) * east_mul_west v hv

/-- Every complex monomial in the polar coordinates is integrated exactly
through the prescribed total degree. -/
theorem exact_mode (a b c : ℕ) (h : a + b + c ≤ N) : R.Exact (mode a b c) := by
  by_cases hab : a = b
  · subst b
    exact R.diagonal a c h
  rw [Exact, R.sum_vertices, cmean_mode_zero hab, mul_zero]
  refine Finset.sum_eq_zero fun z hz => ?_
  have := (R.valid z hz).2
  exact sum_mode_zero (by omega) (by omega) hab c z

end HeightRule

end

end NullPenrose.Characteristic.SkyDesign
