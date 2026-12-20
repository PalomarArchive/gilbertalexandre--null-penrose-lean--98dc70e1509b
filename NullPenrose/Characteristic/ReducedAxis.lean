module

public import NullPenrose.Characteristic.ReducedHierarchy

/-!
# Boost hierarchy from the canonical component values on either axis
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

/-- The inverse has the same weight support. This does not require a
choice of angular coordinates or an explicit formula for the angular inverse. -/
theorem inverse_support (w : Index → ℤ) {G : Mat} (hu : IsUnit G)
    (h : ∀ i j, G i j ≠ 0 → w i + w j = 0) (i j : Index)
    (hne : G⁻¹ i j ≠ 0) : w i + w j = 0 := by
  let W : Mat := Matrix.diagonal fun i => (w i : ℝ)
  have he : W * G + G * W = 0 := by
    ext a b
    simp only [W, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
    by_cases hz : G a b = 0
    · simp [hz]
    · have hw : (w a : ℝ) + (w b : ℝ) = 0 := by exact_mod_cast h a b hz
      linear_combination G a b * hw
  have him : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).mp hu)
  have hmi : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).mp hu)
  have hs := congrArg (fun M => G⁻¹ * M * G⁻¹) he
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul,
    ← Matrix.mul_assoc, him, Matrix.one_mul] at hs
  rw [Matrix.mul_assoc (G⁻¹ * W), hmi, Matrix.mul_one] at hs
  have ht := congrFun (congrFun hs i) j
  simp only [W, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at ht
  have hw : (w i : ℝ) + (w j : ℝ) = 0 := (mul_eq_zero.mp (show ((w i : ℝ) + w j) * G⁻¹ i j = 0
    by linear_combination ht)).resolve_right hne
  exact_mod_cast hw

/-- Index weights for a transverse coordinate `u` and a generator `v`. -/
def axisWeight (u v i : Index) : ℤ :=
  if i = u then 1 else if i = v then -1 else 0

lemma axisWeight_lo (u v i : Index) : -1 ≤ axisWeight u v i := by
  unfold axisWeight
  split_ifs <;> norm_num

lemma axisWeight_neg {u v i : Index} (h : axisWeight u v i < 0) : i = v := by
  unfold axisWeight at h
  split_ifs at h <;> first | assumption | omega

lemma axisWeight_zero {u v i : Index} (h : i ≠ u) (h' : i ≠ v) : axisWeight u v i = 0 := by
  simp [axisWeight, h, h']

theorem WeightedLeg.of_axis {u v : Index} (hne : u ≠ v) {G : Mat} (hu : IsUnit G)
    (hs : G.IsSymm) (h₁ : ∀ i, i ≠ v → G u i = 0) (h₂ : ∀ i, i ≠ u → G v i = 0)
    {B : GaugeData} {p : Coord}
    (hD : ∀ m k l, B.D p m k l ≠ 0 → axisWeight u v m = axisWeight u v k + axisWeight u v l) :
    WeightedLeg B (axisWeight u v) p G G⁻¹ := by
  have hG (i j : Index) (h : G i j ≠ 0) : axisWeight u v i + axisWeight u v j = 0 := by
    have hsym : G j i ≠ 0 := (hs.apply i j).trans_ne h
    by_cases hi : i = u
    · subst i
      have hj : j = v := by_contradiction fun hn => h (h₁ j hn)
      simp [hj,axisWeight, hne.symm]
    by_cases hi' : i = v
    · subst i
      have hj : j = u := by_contradiction fun hn => h (h₂ j hn)
      simp [hj,axisWeight, hne.symm]
    by_cases hj : j = u
    · subst j; exact (hsym (h₁ i hi')).elim
    by_cases hj' : j = v
    · subst j; exact (hsym (h₂ i hi)).elim
    rw [axisWeight_zero hi hi', axisWeight_zero hj hj', add_zero]
  exact ⟨axisWeight_lo u v, hG, inverse_support _ hu hG, hD⟩

/-- First-jet information along a canonical leg. Only the components
containing the generator are needed among the vanishing derivatives.
The condition on the transverse derivative of `g(v,v)` is the affine gauge. -/
structure AxisPath (u v : Index) (K : ℤ)
    (dG : ℝ → Index → Mat) (dA : ℝ → Mat) : Prop where
  nonneg : 0 ≤ K
  tangentG : ∀ x, x ≠ u → ∀ i j t, dG t x i j = dG 0 x i j
  tangentA : ∀ x, x ≠ u → ∀ i t, dA t x i = dA 0 x i
  constantG : ∀ x, x ≠ u → ∀ i, dG 0 x v i = 0 ∧ dG 0 x i v = 0
  constantA : ∀ x, x ≠ u → dA 0 x v = 0
  affine : ∀ t, dG t u v v = 0
  fixedG : ∀ i j, 0 ≤ axisWeight u v i + axisWeight u v j + 1 →
    axisWeight u v i + axisWeight u v j + 1 < K →
    ∀ t, dG t u i j = dG 0 u i j
  fixedA : ∀ i, axisWeight u v i + 1 < K → ∀ t, dA t u i = dA 0 u i
  linearG : ∀ i j, axisWeight u v i + axisWeight u v j + 1 = K →
    LinearAlong (fun t => dG t u i j)
  linearA : ∀ i, axisWeight u v i + 1 = K → LinearAlong (fun t => dA t u i)

namespace AxisPath

variable {u v : Index} {K : ℤ} {dG : ℝ → Index → Mat} {dA : ℝ → Mat}
  (P : AxisPath u v K dG dA)
include P

lemma metric (x i j : Index) :
    Weight K (axisWeight u v x + axisWeight u v i + axisWeight u v j)
      (fun t => dG t x i j) := by
  have hi := axisWeight_lo u v i
  have hj := axisWeight_lo u v j
  by_cases hx : x = u
  · subst x
    have hu : axisWeight u v u = 1 := by simp [axisWeight]
    refine ⟨fun _ => by omega, ?_, fun _ => P.linearG i j (by omega)⟩
    intro he
    by_cases h : 0 ≤ axisWeight u v i + axisWeight u v j + 1
    · exact P.fixedG i j h (by omega)
    · have hvi : i = v := axisWeight_neg (u := u) (by omega)
      have hvj : j = v := axisWeight_neg (u := u) (by omega)
      subst i j
      exact fun t => (P.affine t).trans (P.affine 0).symm
  · refine ⟨?_, fun _ => P.tangentG x hx i j, fun _ =>
      LinearAlong.of_fixed (P.tangentG x hx i j)⟩
    intro he t
    rw [P.tangentG x hx i j t]
    have h := axisWeight_lo u v x
    by_cases hn : axisWeight u v i < 0
    · rw [axisWeight_neg hn]
      exact (P.constantG x hx j).1
    · have hvj : j = v := axisWeight_neg (u := u) (by omega)
      rw [hvj]
      exact (P.constantG x hx i).2

lemma potential (x i : Index) :
    Weight K (axisWeight u v x + axisWeight u v i) (fun t => dA t x i) := by
  have hi := axisWeight_lo u v i
  by_cases hx : x = u
  · subst x
    have hu : axisWeight u v u = 1 := by simp [axisWeight]
    exact ⟨fun _ => by omega, fun _ => P.fixedA i (by omega), fun _ => P.linearA i (by omega)⟩
  · refine ⟨?_, fun _ => P.tangentA x hx i, fun _ => LinearAlong.of_fixed (P.tangentA x hx i)⟩
    intro he t
    have h := axisWeight_lo u v x
    have hvi : i = v := axisWeight_neg (u := u) (by omega)
    rw [P.tangentA x hx i t, hvi]
    exact P.constantA x hx

theorem jetPath : JetPath (axisWeight u v) K dG dA :=
  ⟨P.nonneg, P.metric, P.potential⟩

end AxisPath

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
