module

public import NullPenrose.Uniformization.AngularJet

/-!
# Increasing the differentiability order of a sky function space

Use the original norm of the function plus the largest of the three
norms of its partial derivatives on the unit sphere. This is a Banach
algebra norm by the product rule and closedness of angular differentiation.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Filter Topology Angular
open NullPenrose.Fit NullPenrose.SphereGreenOperator

variable {e : Exponent} [s : FunctionScale e]

def nextAlg : Subalgebra ℝ Scalar where
  carrier := {f | OneMore f}
  add_mem' := fun hf hg => OneMore.add hf hg
  mul_mem' := fun hf hg => OneMore.mul hf hg
  algebraMap_mem' := fun c => OneMore.const c

def Higher := ↥nextAlg

namespace Higher

instance : CommRing Higher := inferInstanceAs (CommRing ↥nextAlg)
instance : Algebra ℝ Higher := inferInstanceAs (Algebra ℝ ↥nextAlg)

def value (f : Higher) : Scalar := (show ↥nextAlg from f).val

lemma more (f : Higher) : OneMore f.value := (show ↥nextAlg from f).property

def ofMore (f : Sph → ℝ) (h : OneMore f) : Higher :=
  (⟨Scalar.ofRegular _ h.val, h⟩ : ↥nextAlg)

@[simp] lemma ofMore_apply (f : Sph → ℝ) (h : OneMore f) (x : Sph) :
    (ofMore f h).value x = f x := rfl

@[ext] theorem ext {f g : Higher} (h : ∀ x, f.value x = g.value x) : f = g :=
  Subtype.ext (Scalar.ext h)

@[simp] lemma zero_value : (0 : Higher).value = 0 := rfl
@[simp] lemma one_value : (1 : Higher).value = 1 := rfl
@[simp] lemma add_value (f g : Higher) : (f + g).value = f.value + g.value := rfl
@[simp] lemma sub_value (f g : Higher) : (f - g).value = f.value - g.value := rfl
@[simp] lemma mul_value (f g : Higher) : (f * g).value = f.value * g.value := rfl
@[simp] lemma smul_value (r : ℝ) (f : Higher) : (r • f).value = r • f.value := rfl

def der (f : Higher) : Columns := fun i => Scalar.ofRegular _ (f.more.partialD i)

lemma der_eval (f : Higher) (i : Fin 3) (x : Sph) :
    f.der i x = partialD f.value i x := rfl

lemma der_add (f g : Higher) : (f + g).der = f.der + g.der := by
  ext i x
  change fderiv ℝ (fun p => extend f.value p + extend g.value p) x (axis i) = _
  rw [fderiv_fun_add (f.more.diff x) (g.more.diff x)]
  rfl

lemma der_smul (r : ℝ) (f : Higher) : (r • f).der = r • f.der := by
  ext i x
  change fderiv ℝ (r • extend f.value) x (axis i) = _
  rw [fderiv_const_smul (f.more.diff x)]
  rfl

lemma der_sub (f g : Higher) : (f - g).der = f.der - g.der := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, der_add, der_smul, neg_one_smul, sub_eq_add_neg]

lemma der_mul (f g : Higher) (i : Fin 3) :
    (f * g).der i = f.value * g.der i + g.value * f.der i :=
  Scalar.ext (f.more.mul_rule g.more i)

lemma der_zero : (0 : Higher).der = 0 := by
  simpa using der_smul 0 (0 : Higher)

instance : Norm Higher := ⟨fun f => ‖f.value‖ + ‖f.der‖⟩

lemma norm_def (f : Higher) : ‖f‖ = ‖f.value‖ + ‖f.der‖ := rfl

lemma value_le (f : Higher) : ‖f.value‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right (norm_nonneg _)
lemma der_le (f : Higher) : ‖f.der‖ ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

lemma der_mul_norm (f g : Higher) :
    ‖(f * g).der‖ ≤ ‖f.value‖ * ‖g.der‖ + ‖g.value‖ * ‖f.der‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  rw [der_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm g.der i) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm f.der i) (norm_nonneg _))

theorem normCore : NormedSpace.Core ℝ Higher where
  norm_nonneg f := add_nonneg (norm_nonneg _) (norm_nonneg _)
  norm_smul r f := by
    rw [norm_def, norm_def, smul_value, der_smul, norm_smul, norm_smul, mul_add]
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def, add_value, der_add]
    linarith [norm_add_le f.value g.value, norm_add_le f.der g.der]
  norm_eq_zero_iff f := by
    constructor
    · intro h
      have hv := norm_le_zero_iff.mp (f.value_le.trans h.le)
      exact Subtype.ext hv
    · rintro rfl
      rw [norm_def, zero_value, der_zero, norm_zero, norm_zero, add_zero]

instance : NormedAddCommGroup Higher := NormedAddCommGroup.ofCore normCore

instance : NormedCommRing Higher where
  __ : NormedAddCommGroup Higher := inferInstance
  __ : CommRing Higher := inferInstance
  norm_mul_le f g := by
    rw [norm_def, norm_def, norm_def, mul_value]
    nlinarith [norm_mul_le f.value g.value, der_mul_norm f g,
      mul_nonneg (norm_nonneg f.der) (norm_nonneg g.der)]

instance : NormedAlgebra ℝ Higher where
  __ : Algebra ℝ Higher := inferInstance
  norm_smul_le r f := (normCore.norm_smul r f).le

def forget : Higher →L[ℝ] Scalar :=
  LinearMap.mkContinuous
    ({ toFun := value, map_add' := add_value, map_smul' := smul_value } : Higher →ₗ[ℝ] Scalar)
    1 (fun f => by rw [one_mul]; exact f.value_le)

def derivative : Higher →L[ℝ] Columns :=
  LinearMap.mkContinuous
    ({ toFun := der, map_add' := der_add, map_smul' := der_smul } : Higher →ₗ[ℝ] Columns)
    1 (fun f => by rw [one_mul]; exact f.der_le)

instance : CompleteSpace Higher := Metric.complete_of_cauchySeq_tendsto fun u hu => by
  have hs : CauchySeq (fun n => (u n).value) := forget.uniformContinuous.comp_cauchySeq hu
  have hd : CauchySeq (fun n => (u n).der) := derivative.uniformContinuous.comp_cauchySeq hu
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hs
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hd
  obtain ⟨h, he⟩ := Angular.closed (fun n => (u n).more) (fun n => der_eval (u n)) hg hv
  let f : Higher := (⟨g, h⟩ : ↥nextAlg)
  have he' : v = f.der := funext fun i => Scalar.ext (he i)
  refine ⟨f, ?_⟩
  rw [he'] at hv
  rw [tendsto_iff_norm_sub_tendsto_zero] at hg hv ⊢
  simp_rw [norm_def, sub_value, der_sub]
  have heq : f.value = g := rfl
  simpa only [add_zero, heq] using hg.add hv

def embed : Higher →A[ℝ] SF where
  toFun f := f.value.sf
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  cont := Scalar.forget.continuous.comp forget.continuous

end Higher

end

end NullPenrose.Uniformization
