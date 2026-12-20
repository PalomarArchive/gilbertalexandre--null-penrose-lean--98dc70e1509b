module

public import NullPenrose.Uniformization.FGDerivatives

/-!
# Compact angular inverse and trace estimates

The compact induced metric is extended by its round radial eigenvalue.
Its matrix is the identity at the wall. The determinant, adjugate and
inverse retain smooth boundary germs, and the inverse differs from the
identity to the same order as the metric. Contracting with tangential
tensors removes the auxiliary radial direction.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK

open Matrix
abbrev Mat := Matrix J J ℝ
abbrev Tensor := X → Mat
abbrev Vector := X → V3

def SmoothTensor (Q : Tensor) : Prop :=
  ∀ i j, Regular (fun p => Q p i j)

def SmoothVector (v : Vector) : Prop :=
  ∀ i, Regular (fun p => v p i)

lemma Regular.prod {ι : Type*} {a : ι → Scalar} (s : Finset ι)
    (ha : ∀ i, Regular (a i)) : Regular (fun p => ∏ i ∈ s, a i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Regular.const 1
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (ha i).mul ih

namespace SmoothTensor
variable {Q R : Tensor}

lemma constant (M : Mat) : SmoothTensor (fun _ => M) :=
  fun _ _ => Regular.const _

lemma det (h : SmoothTensor Q) : Regular (fun p => (Q p).det) := by
  simp_rw [Matrix.det_apply']
  exact Regular.sum fun σ =>
    (Regular.const _).mul (Regular.prod _ (fun i => h (σ i) i))

lemma inv (h : SmoothTensor Q) (h₀ : ∀ x, Q (wall x) = 1) :
    SmoothTensor (fun p => (Q p)⁻¹) := by
  intro i j
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv, Matrix.adjugate_apply]
  refine (h.det.inv (fun x => by simp [h₀])).mul (SmoothTensor.det ?_)
  intro k l
  by_cases e : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact Regular.const _
  · simp only [Matrix.updateRow_ne e]
    exact h _ _

lemma mul (h : SmoothTensor Q) (g : SmoothTensor R) :
    SmoothTensor (fun p => Q p * R p) :=
  fun i j => Regular.sum fun k => (h i k).mul (g k j)

lemma mulVec (h : SmoothTensor Q) {v : Vector} (g : SmoothVector v) :
    SmoothVector (fun p => Q p *ᵥ v p) :=
  fun i => Regular.sum fun k => (h i k).mul (g k)

lemma det_unit (h : SmoothTensor Q) (h₀ : ∀ x, Q (wall x) = 1) :
    ∀ᶠ p in collar, IsUnit (Q p).det := by
  filter_upwards [h.det.ne (fun x => by simp [h₀])] with p hp
  exact isUnit_iff_ne_zero.mpr hp

lemma inv_estimate (h : SmoothTensor Q) {k : ℕ} (hk : 0 < k)
    (he : ∀ i j, Agree k (fun p => Q p i j) (fun _ => (1 : Mat) i j)) (i j : J) :
    Agree k (fun p => (Q p)⁻¹ i j) (fun _ => (1 : Mat) i j) := by
  have h₀ : ∀ x, Q (wall x) = 1 := fun x => Matrix.ext fun a b => (he a b).boundary hk x
  have hi := h.inv h₀
  refine ⟨hi i j, Regular.const _, ?_⟩
  have hb := Flat.sum (fun a => (he a j).err.mul_left (hi i a))
  refine hb.neg.congr ((hi i j).sub (Regular.const _)) ?_
  filter_upwards [h.det_unit h₀] with p hp
  change -((Q p)⁻¹ * (Q p - 1)) i j = _
  rw [mul_sub, Matrix.nonsing_inv_mul _ hp, mul_one, Matrix.sub_apply, neg_sub]

end SmoothTensor

lemma SmoothVector.dot {v w : Vector} (hv : SmoothVector v) (hw : SmoothVector w) :
    Regular (fun p => v p ⬝ᵥ w p) :=
  Regular.sum fun i => (hv i).mul (hw i)

lemma SmoothVector.dot_flat {v w : Vector} {k j : ℕ}
    (hv : ∀ i, Flat k (fun p => v p i)) (hw : ∀ i, Flat j (fun p => w p i)) :
    Flat (k+j) (fun p => v p ⬝ᵥ w p) :=
  Flat.sum fun i => (hv i).mul (hw i)

lemma SmoothTensor.mulVec_flat {Q : Tensor} (h : SmoothTensor Q) {v : Vector}
    {k : ℕ} (hv : ∀ i, Flat k (fun p => v p i)) (i : J) :
    Flat k (fun p => (Q p *ᵥ v p) i) :=
  Flat.sum fun j => (hv j).mul_left (h i j)

/-- The quadratic form of a matrix field with identity boundary value
is uniformly positive on nearby nonzero vectors. -/
lemma SmoothTensor.positive {Q : Tensor} (h : SmoothTensor Q)
    (h₀ : ∀ x, Q (wall x) = 1) :
    ∀ᶠ p in collar, ∀ v : V3, v ≠ 0 → 0 < v ⬝ᵥ Q p *ᵥ v := by
  refine collar_of_near fun x => ?_
  have hp : ∀ᶠ p in 𝓝 (wall x), ∀ v ∈ Metric.sphere (0:V3) 1, 0 < v ⬝ᵥ Q p *ᵥ v := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
    intro v hv
    have hv0 : v ≠ 0 := by intro hz; simp [hz] at hv
    have hv' : 0 < v ⬝ᵥ Q (wall x) *ᵥ v := by
      rw [h₀, Matrix.one_mulVec]
      exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i)))
        (Ne.symm (mt dotProduct_self_eq_zero.mp hv0))
    have hc : ContDiffAt ℝ ∞ (fun y : X × V3 => y.2 ⬝ᵥ Q y.1 *ᵥ y.2) (wall x,v) := by
      simp only [dotProduct, Matrix.mulVec]
      exact ContDiffAt.sum (fun i _ =>
        (by fun_prop : ContDiffAt ℝ ∞ (fun y : X × V3 => y.2 i) (wall x,v)).mul
          (ContDiffAt.sum fun j _ =>
            (((h i j x).comp (f := Prod.fst) (wall x,v) contDiffAt_fst).mul (by fun_prop))))
    exact continuousAt_const.eventually_lt hc.continuousAt hv'
  filter_upwards [hp] with p hp'
  intro v hv
  have hv' := hp' (‖v‖⁻¹ • v)
    (by rw [Metric.mem_sphere,dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hv'
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hv' (by positivity)) (by positivity)

/-- Projection on the tangent plane of the unit round sky. -/
def P (p : X) : Mat := 1 - vecMulVec p.2 p.2

lemma smooth_P : SmoothTensor P := fun i j =>
  (Regular.const _).sub ((Regular.coord i).mul (Regular.coord j))

lemma P_mulVec (p : X) (v : V3) : P p *ᵥ v = project p.2 v := by
  rw [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, project_apply]
  congr 1
  ext i
  simp [mul_comm]

lemma P_self (z : ℝ) (x : Sph) : P (cut z x) *ᵥ pt x = 0 := by
  rw [P_mulVec]
  exact project_self x

lemma P_trace (z : ℝ) (x : Sph) : Matrix.trace (P (cut z x)) = 2 := by
  rw [P, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_vecMulVec, cut, pt_dot_self]
  norm_num [J]

lemma P_symm (p : X) : (P p).IsSymm := by
  unfold P
  exact (show (1 : Mat).IsSymm from Matrix.transpose_one).sub (by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm])

lemma P_apply (p : X) (i j : J) : P p i j = (project p.2 (axis j)) i := by
  rw [← P_mulVec, axis]
  simp [Matrix.mulVec, dotProduct_single]

lemma P_tangent (x : Sph) (i : J) :
    project (pt x) (axis i) ⬝ᵥ pt x = 0 := by
  rw [dotProduct_comm]
  exact project_tan _ _

lemma tangent_gradient {f : Scalar} {z : ℝ} {x : Sph} (_hf : DifferentiableAt ℝ f (cut z x)) :
    pt x ⬝ᵥ (fun i => da i f (cut z x)) = 0 := by
  let L := fderiv ℝ f (cut z x)
  have he : ∑ i, pt x i • ((0,project (pt x) (axis i)) : X) = 0 := by
    have ha : ∑ i, pt x i • axis i = pt x := by
      ext j
      simp [axis, Pi.single_apply, Finset.sum_apply]
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.smul_snd, ← map_smul]
      rw [← map_sum, ha, project_self]
      rfl
  have h := congrArg L he
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
  exact h

/-- The trace pairing in ambient coordinates. The tensor in the second
slot vanishes in the radial direction for the geometric applications. -/
def contract (Q B : Tensor) (p : X) : ℝ := Matrix.trace (Q p * B p)

lemma regular_contract {Q B : Tensor} (hq : SmoothTensor Q) (hb : SmoothTensor B) :
    Regular (contract Q B) := Regular.sum fun i => hq.mul hb i i

lemma flat_contract {Q B : Tensor} {k : ℕ} (hq : SmoothTensor Q)
    (hb : ∀ i j, Flat k (fun p => B p i j)) : Flat k (contract Q B) :=
  Flat.sum fun i => Flat.sum fun j => (hb j i).mul_left (hq i j)

/-- If Q = I + O(z^k) and B = O(z^j), the inverse may be replaced by I
in the trace at a cost O(z^(k+j)). -/
lemma contract_estimate {Q B B₀ : Tensor} {k j : ℕ}
    (hq : ∀ a b, Agree k (fun p => Q p a b) (fun _ => (1 : Mat) a b))
    (hb : ∀ a b, Flat j (fun p => B p a b))
    (h₀ : ∀ a b, Agree (k+j) (fun p => B p a b) (fun p => B₀ p a b)) :
    Agree (k+j) (contract Q B) (fun p => Matrix.trace (B₀ p)) := by
  have hr : Regular (contract Q B) :=
    regular_contract (fun a b => (hq a b).left) (fun a b => (hb a b).reg)
  have ht : Regular (fun p => Matrix.trace (B₀ p)) := Regular.sum fun i => (h₀ i i).right
  refine ⟨hr, ht, ?_⟩
  have h := Flat.sum (fun i =>
    (Flat.sum (fun l => (hq i l).err.mul (hb l i))).add (h₀ i i).err)
  refine h.congr (hr.sub ht) (Eventually.of_forall fun p => ?_)
  change Matrix.trace ((Q p - 1) * B p + (B p - B₀ p)) = Matrix.trace (Q p * B p) - _
  rw [sub_mul, one_mul, sub_add_sub_cancel, Matrix.trace_sub]

lemma trace_scalar_project (z a : ℝ) (x : Sph) :
    Matrix.trace (a • P (cut z x)) = 2 * a := by
  rw [Matrix.trace_smul, P_trace, smul_eq_mul,mul_comm]


end NullPenrose.Uniformization.FG
end
