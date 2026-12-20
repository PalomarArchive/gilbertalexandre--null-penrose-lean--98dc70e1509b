module

public import NullPenrose.Uniformization.FunctionScale
public import NullPenrose.Uniformization.RadialJets

/-!
# Vectors, matrices and integral constraints in the sky algebra

A matrix is stored by columns so its component at `(j,i)` is the
`i`-th coordinate of the image of the `j`-th basis vector. All
evaluations are continuous in the Hölder norm. This makes the
pointwise tangent equations and the global orthogonality constraints
compatible with passage to the norm limit.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open MeasureTheory Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK

abbrev V := Fin 3 → Scalar
abbrev Index := Fin 3 × Fin 3
abbrev M := Index → Scalar

/-- Read a vector at a sky point. -/
def value (x : Sph) : V →L[ℝ] V3 := SphericalExp.evalV (Scalar.atSky x)

lemma value_apply (v : V) (x : Sph) (i : Fin 3) : value x v i = v i x := rfl

lemma value_holder (v : V) (i : Fin 3) : Regular (fun x => value x v i) := (v i).regular

lemma value_cont (v : V) : Continuous (fun x => value x v) :=
  continuous_pi fun i => (value_holder v i).continuous

lemma value_joint : Continuous (fun p : Sph × V => value p.1 p.2) := by
  apply continuous_pi
  intro i
  have h : Continuous (fun p : Sph × V => Scalar.forget (p.2 i)) :=
    Scalar.forget.continuous.comp ((continuous_apply i).comp continuous_snd)
  exact h.eval continuous_fst

lemma value_norm (v : V) (x : Sph) : ‖value x v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i =>
    ((v i).norm_value x).trans (norm_le_pi_norm v i)

lemma V_ext {v w : V} (h : ∀ x, value x v = value x w) : v = w := by
  ext i x
  exact congrFun (h x) i

/-- Evaluate the matrix field as an ambient operator. -/
def mat (A : M) (x : Sph) : End3 :=
  ContinuousLinearMap.pi fun i => dotLV (fun j => A (j, i) x)

lemma mat_apply (A : M) (x : Sph) (u : V3) (i : Fin 3) :
    mat A x u i = ∑ j, A (j, i) x * u j := rfl

lemma mat_basis (A : M) (x : Sph) (j i : Fin 3) : mat A x (basis j) i = A (j, i) x := by
  simp [mat_apply, basis, Pi.single_apply]

lemma M_ext {A B : M} (h : ∀ x, mat A x = mat B x) : A = B := by
  ext ⟨j, i⟩ x
  rw [← mat_basis, ← mat_basis, h]

lemma mat_holder (A : M) : IsTensor (mat A) := by
  intro i j
  simp_rw [mat_basis]
  exact (A (j,i)).regular

lemma mat_holder_apply (A : M) (u : V3) (i : Fin 3) :
    Regular (fun x => mat A x u i) :=
  holder_sum (fun j x => A (j,i) x * u j)
    (fun j => holder_mul (A (j,i)).regular (holder_const _))

lemma mat_cont (A : M) : Continuous (mat A) :=
  continuous_clm_apply.mpr fun u => continuous_pi fun i => (mat_holder_apply A u i).continuous

lemma mat_norm (A : M) (x : Sph) : ‖mat A x‖ ≤ 3 * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3 * ‖A‖ * ‖u‖)).mpr
  intro i
  rw [mat_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (j : Fin 3) : ‖A (j, i) x * u j‖ ≤ ‖A‖ * ‖u‖ := by
    rw [norm_mul]
    exact mul_le_mul (((A (j,i)).norm_value x).trans (norm_le_pi_norm A (j,i)))
      (norm_le_pi_norm u j) (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  simp [mul_assoc]

/-- Matrix evaluation as a continuous linear map. -/
def matL (x : Sph) : M →L[ℝ] End3 :=
  LinearMap.mkContinuous
    ({ toFun := fun A => mat A x
       map_add' := by
         intro A B
         ext u i
         simp [mat_apply, add_mul, Finset.sum_add_distrib]
       map_smul' := by
         intro c A
         ext u i
         simp [mat_apply, Finset.mul_sum, mul_assoc] } : M →ₗ[ℝ] End3)
    3 (fun A => mat_norm A x)

lemma matL_apply (x : Sph) (A : M) : matL x A = mat A x := rfl

lemma mat_joint : Continuous (fun p : Sph × M => mat p.2 p.1) := by
  apply continuous_clm_apply.mpr
  intro u
  apply continuous_pi
  intro i
  simp only [mat_apply]
  refine continuous_finsetSum _ fun j _ => ?_
  have h : Continuous (fun p : Sph × M => Scalar.forget (p.2 (j,i))) :=
    Scalar.forget.continuous.comp ((continuous_apply (j,i)).comp continuous_snd)
  exact (h.eval continuous_fst).mul continuous_const

lemma mat_add (A B : M) (x : Sph) : mat (A + B) x = mat A x + mat B x :=
  map_add (matL x) A B

lemma mat_sub (A B : M) (x : Sph) : mat (A - B) x = mat A x - mat B x :=
  map_sub (matL x) A B

lemma mat_smul (c : ℝ) (A : M) (x : Sph) : mat (c • A) x = c • mat A x :=
  map_smul (matL x) c A

lemma mat_zero (x : Sph) : mat 0 x = 0 := map_zero (matL x)

/-- Every componentwise Hölder endomorphism has an encoding. -/
def entries (T : Sph → End3) (h : IsTensor T) : M :=
  fun ji => Scalar.ofRegular (fun x => T x (basis ji.1) ji.2) (h ji.2 ji.1)

lemma mat_entries (T : Sph → End3) (h : IsTensor T) (x : Sph) :
    mat (entries T h) x = T x := by
  ext u i
  exact component_sum (T x) u i

/-- The pairing with a fixed smooth mode is continuous linear. -/
def test (ω w : V3) : V →L[ℝ] ℝ :=
  avgL.comp (∑ i : Fin 3,
    (ContinuousLinearMap.mul ℝ SF ⟨fun x => sixField ω w (pt x) i,
      (coord i).continuous.comp ((cont_six _ _).comp continuous_pt)⟩).comp
      (Scalar.forget.comp (ContinuousLinearMap.proj i)))

lemma test_eq (ω w : V3) (v : V) :
    test ω w v = ∫ x, value x v ⬝ᵥ sixField ω w (pt x) ∂skyMeasure := by
  have hc := cont_dot (value_cont v)
    (show Continuous (fun x => sixField ω w (pt x)) from (cont_six _ _).comp continuous_pt)
  rw [integral_skyMeasure hc.aestronglyMeasurable]
  have hm (f g : SF) : ContinuousLinearMap.mul ℝ SF f g = f * g := rfl
  simp only [test, ContinuousLinearMap.comp_apply, Fin.sum_univ_three, add_apply,
    ContinuousLinearMap.proj_apply, hm, Scalar.forget_apply]
  change avg _ = _
  unfold avg
  congr 1
  ext s
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, dot3,
    value_apply]
  rw [mul_comm (v 0 _), mul_comm (v 1 _), mul_comm (v 2 _)]
  rfl

lemma gauge_iff (v : V) :
    Gauge (fun x => value x v) ↔ ∀ ω w, test ω w v = 0 := by
  simp only [Gauge, test_eq]

end

end NullPenrose.Uniformization.Sky
