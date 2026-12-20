module

public import NullPenrose.ShearedComplete.GraphMoments
public import NullPenrose.ShearedComplete.LawEquivalence

/-!
# Rotation of a physical coframe before and after fitting

The physical generator can be given once in a polar frame. Its complex-linear
part is unchanged by a pointwise change of oriented axes. The antilinear part
acquires the constant spin-two phase along that generator.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay

namespace Turn

def basis (a : ℝ) (U : Fin 2 → V3) (i : Fin 2) : V3 :=
  if i = 0 then cos a • U 0 + sin a • U 1 else -sin a • U 0 + cos a • U 1

def matrix (a : ℝ) (M : M2) : M2 := (Rot a)ᵀ * M * Rot a

def vec (a : ℝ) (p : Plane) : Plane := (Rot a)ᵀ *ᵥ p

def phase (a : ℝ) : ℂ := (⟨cos a, -sin a⟩ : ℂ)^2

variable (a : ℝ)

lemma norm_phase : Complex.normSq (phase a) = 1 := by
  have he : Complex.normSq (⟨cos a, -sin a⟩ : ℂ) = 1 := by
    simp only [Complex.normSq_apply, neg_mul_neg]
    simpa [sq] using cos_sq_add_sin_sq a
  rw [phase, map_pow, he, one_pow]

lemma phase_pair (z w : ℂ) :
    (starRingEnd ℂ) (phase a * z) * (phase a * w) = (starRingEnd ℂ) z * w := by
  have h : (starRingEnd ℂ) (phase a) * phase a = 1 := by
    rw [mul_comm, Complex.mul_conj, norm_phase, Complex.ofReal_one]
  rw [map_mul, mul_mul_mul_comm, h, one_mul]

lemma matrix_ofPM (z w : ℂ) :
    matrix a (ofPM z w) = ofPM z (phase a * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, ofPM, Rot, phase, Matrix.mul_apply, Fin.sum_univ_two, sq]
  · linear_combination z.re * cos_sq_add_sin_sq a
  · linear_combination -z.im * cos_sq_add_sin_sq a
  · linear_combination z.im * cos_sq_add_sin_sq a
  · linear_combination z.re * cos_sq_add_sin_sq a

lemma matrix_adjoint (E : M2) : matrix a (adj E) = adj (matrix a E) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, Rot, Matrix.mul_apply, adj, Fin.sum_univ_two] <;> ring

lemma matrix_cof (E : M2) : matrix a (cof E) = cof (matrix a E) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, Rot, Matrix.mul_apply, cof, Fin.sum_univ_two] <;> ring

lemma orthogonal : Rot a * (Rot a)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rot, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first | ring1 | linear_combination cos_sq_add_sin_sq a

lemma matrix_mul (E F : M2) : matrix a (E * F) = matrix a E * matrix a F := by
  simp only [matrix, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Rot a), orthogonal, Matrix.one_mul]

lemma matrix_transpose (E : M2) : matrix a Eᵀ = (matrix a E)ᵀ := by
  simp [matrix, Matrix.transpose_mul, Matrix.mul_assoc]

lemma matrix_smul (c : ℝ) (E : M2) : matrix a (c • E) = c • matrix a E := by
  simp [matrix]

lemma matrix_vec (E : M2) (p : Plane) :
    matrix a E *ᵥ vec a p = vec a (E *ᵥ p) := by
  simp only [matrix, vec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [orthogonal, Matrix.mul_one]

lemma vec_add (p q : Plane) : vec a (p + q) = vec a p + vec a q := Matrix.mulVec_add _ _ _
lemma vec_sub (p q : Plane) : vec a (p - q) = vec a p - vec a q := Matrix.mulVec_sub _ _ _
lemma vec_smul (c : ℝ) (p : Plane) : vec a (c • p) = c • vec a p := Matrix.mulVec_smul _ _ _

lemma vec_zero (p : Plane) : vec a p 0 = cos a * p 0 + sin a * p 1 := by
  simp [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Rot]

lemma vec_one (p : Plane) : vec a p 1 = -sin a * p 0 + cos a * p 1 := by
  simp [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Rot]

lemma vec_norm (p : Plane) :
    (vec a p 0)^2 + (vec a p 1)^2 = p 0^2 + p 1^2 := by
  rw [vec_zero, vec_one]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * cos_sq_add_sin_sq a

lemma vec_P (E : M2) (p : Plane) : P (matrix a E) (vec a p) = vec a (P E p) := by
  rw [P_eq, P_eq, ← matrix_cof, matrix_vec]

lemma project_basis (U : Fin 2 → V3) (v : V3) :
    project (basis a U) v = vec a (project U v) := by
  ext i
  fin_cases i <;> simp [vec_zero, vec_one, project, basis, dotProduct_add, dotProduct_smul]

lemma dual_basis (U : Fin 2 → V3) (f : V3 →L[ℝ] ℝ) :
    (fun i => f (basis a U i)) = vec a (fun i => f (U i)) := by
  ext i
  fin_cases i <;> simp [vec_zero, vec_one, basis]

lemma block_basis (U : Fin 2 → V3) (M : Endo) :
    block (basis a U) M = matrix a (block U M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, basis, matrix, Rot, Matrix.mul_apply, Fin.sum_univ_two, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul] <;> ring

lemma represents {U : Fin 2 → V3} {n : V3} {M : Endo} {E : M2} (h : Represents U n M E) :
    Represents (basis a U) n M (matrix a E) where
  matrix := by rw [block_basis, h.matrix, matrix_adjoint]
  normal i := by fin_cases i <;> simp [basis, dotProduct_add, dotProduct_smul, h.normal]
  tangent i := by fin_cases i <;> simp [basis, add_dotProduct, smul_dotProduct, h.tangent]

def ray (X : ShearRay) : ShearRay where
  T := X.T
  hT := X.hT
  u := X.u
  hTu := X.hTu
  α := X.α
  α₁ := X.α₁
  α₂ := X.α₂
  β s := phase a * X.β s
  β₁ s := phase a * X.β₁ s
  β₂ s := phase a * X.β₂ s
  j := X.j
  hα := X.hα
  hα₁c := X.hα₁c
  hα₂ := X.hα₂
  hβ s hs := (X.hβ s hs).const_mul _
  hβc := continuousOn_const.mul X.hβc
  hβ₁c := continuousOn_const.mul X.hβ₁c
  hβ₂ s hs := (X.hβ₂ s hs).const_mul _
  hαtail := X.hαtail
  hβtail s hs := by rw [X.hβtail s hs, mul_zero]
  hβ₁tail s hs := by rw [X.hβ₁tail s hs, mul_zero]
  hdet s hs := by rw [map_mul, norm_phase, one_mul]; exact X.hdet s hs
  hcof s hs := by rw [phase_pair]; exact X.hcof s hs
  htwist s hs := by rw [phase_pair, map_mul, norm_phase, one_mul]; exact X.htwist s hs
  hjc := X.hjc
  hj0 := X.hj0
  hjtail := X.hjtail

lemma ray_r (X : ShearRay) (s : ℝ) : (ray a X).r s = X.r s := by
  simp [ShearRay.r, ShearRay.ρ, ray, norm_phase]

end Turn



/-- The physical coframe, independent of all comparison data. -/
def E (X : ShearRay) (s : ℝ) : M2 := ofPM (X.α s) (X.β s)

/-- Its radial derivative, with the interior trace at the jump. -/
def E₁ (X : ShearRay) (s : ℝ) : M2 := ofPM (X.α₁ s) (X.β₁ s)

/-- The optical tensor in the moving orthonormal frame. -/
def expansion (X : ShearRay) (s : ℝ) : M2 :=
  (E X s).det⁻¹ • (E₁ X s * adj (E X s))

lemma expansion_eq (N : NonzeroImpactRay) (s : ℝ) :
    expansion N.X s = optical N s := by
  have hd : (E N.X s).det = Dt N s := frame_det _ _
  have h0 : ∀ i, E N.X s 0 i = N.x s i := fun _ => rfl
  have h1 : ∀ i, E N.X s 1 i = N.y s i := fun _ => rfl
  have g0 : ∀ i, E₁ N.X s 0 i = N.x₁ s i := fun _ => rfl
  have g1 : ∀ i, E₁ N.X s 1 i = N.y₁ s i := fun _ => rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expansion, hd, optical, Matrix.mul_apply, Fin.sum_univ_two, adj,
      h0, h1, g0, g1, a00, a01, a10, a11, wedge, div_eq_mul_inv] <;> ring

lemma turn_E (a : ℝ) (X : ShearRay) (s : ℝ) :
    E (Turn.ray a X) s = Turn.matrix a (E X s) :=
  (Turn.matrix_ofPM a _ _).symm

lemma turn_E₁ (a : ℝ) (X : ShearRay) (s : ℝ) :
    E₁ (Turn.ray a X) s = Turn.matrix a (E₁ X s) :=
  (Turn.matrix_ofPM a _ _).symm

lemma turn_expansion (a : ℝ) (X : ShearRay) (s : ℝ) :
    expansion (Turn.ray a X) s = Turn.matrix a (expansion X s) := by
  rw [expansion, turn_E, turn_E₁, expansion, Turn.matrix_smul, Turn.matrix_mul,
    Turn.matrix_adjoint]
  exact congrArg (fun t : ℝ => t⁻¹ • (Turn.matrix a (E₁ X s) * adj (Turn.matrix a (E X s))))
    (det_conj_rot _ _)

end

end NullPenrose.ShearedFit
