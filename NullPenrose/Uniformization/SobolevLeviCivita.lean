module

public import NullPenrose.Uniformization.SobolevConnection

/-!
# Metric compatibility of the angular connection

The inverse used to raise the first Christoffel index is a genuine
inverse on the tangent bundle by the area constraint. Lowering that
index recovers the Koszul formula. Hence the resulting correction to
the round connection is torsion-free and compatible with the angular
metric.
-/

@[expose] public section

set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Ambient

noncomputable section

open MeasureTheory Filter Topology
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Sobolev

variable {α : Exponent} [S : FunctionScale α]
variable {D : Gradient} {A T : M} {H G : Two}

lemma inverse_metric (ha : Covariant A) (hu : UnitArea A)
    (h : Extends 2 (A-round) H) (x : Sph) (i j : Idx) :
    ∑ l, inverse H l j (pt x) * A (i,l) x = sphere i j (pt x) := by
  have hv := inverseEntry_applied A x _ (tangential ha x (basis i)) j
  simp only [mat_basis, cofactor_inverse ha hu] at hv
  simp only [h.inverse_eq]
  rw [hv, ← mat_round, mat_basis, round_entry]
  rfl

lemma inverse_symmetric (ht : Covariant T)
    (h : Extends 2 T H) (x : Sph) (i j : Idx) :
    inverse H i j (pt x) = inverse H j i (pt x) := by
  rw [h.inverse_eq, h.inverse_eq, inverseEntry, inverseEntry,
    entry_symm (cofactor_covariant ht) i j]
  simp only [eq_comm]

lemma tangentD_sphere (i j k : Idx) (v : V3) :
    tangentD k (sphere i j) v = -(sphere k i v * v j + v i * sphere k j v) := by
  have hi : fderiv ℝ (CK.coord i) v (project v (basis k)) = sphere k i v := by
    rw [(CK.coord i).fderiv, project_apply]
    change (basis k - (v ⬝ᵥ basis k) • v) i = _
    simp [sphere, basis, Pi.single_apply, dotProduct, mul_ite, eq_comm]
  have hj : fderiv ℝ (CK.coord j) v (project v (basis k)) = sphere k j v := by
    rw [(CK.coord j).fderiv, project_apply]
    change (basis k - (v ⬝ᵥ basis k) • v) j = _
    simp [sphere, basis, Pi.single_apply, dotProduct, mul_ite, eq_comm]
  let c : ℝ := if i = j then 1 else 0
  change fderiv ℝ ((fun _ => c) - (⇑(CK.coord i)) * (⇑(CK.coord j))) v (project v (basis k)) = _
  have h := (hasFDerivAt_const c v (𝕜 := ℝ)).sub
    ((CK.coord i).hasFDerivAt.mul (CK.coord j).hasFDerivAt)
  rw [h.fderiv]
  rw [(CK.coord i).fderiv] at hi
  rw [(CK.coord j).fderiv] at hj
  simp only [sub_apply, zero_apply, add_apply, smul_apply, smul_eq_mul, hi, hj]
  change 0 - (v i * sphere k j v + v j * sphere k i v) = _
  ring

lemma deriv_sphere (k i j : Idx) (v : V3) : deriv sphere k i j v = 0 := by
  rw [deriv, tangentD_sphere, show sphere i k v = sphere k i v by
    simp [sphere, eq_comm, mul_comm]]
  ring

lemma deriv_sub_sphere (h : Extends 2 A G) (k i j : Idx) (v : V3) :
    deriv (G-sphere) k i j v = deriv G k i j v := by
  have hd : tangentD k ((G-sphere) i j) v =
      tangentD k (G i j) v - tangentD k (sphere i j) v := by
    change fderiv ℝ (G i j - sphere i j) v (project v (basis k)) = _
    rw [fderiv_sub ((h.at_one.smooth i j).differentiable one_ne_zero v)
      ((extends_sphere.smooth i j).differentiable one_ne_zero v)]
    rfl
  have he := deriv_sphere k i j v
  rw [deriv, hd, deriv]
  rw [deriv] at he
  simp only [Pi.sub_apply]
  linarith

variable (hD : ClassicalGradient D) (ha : Covariant A) (hu : UnitArea A)

include hD ha hu

lemma lower_identity (h : Extends 2 (A-round) H) (x : Sph) (i j k : Idx) :
    ∑ l, A (k,l) x * gamma H l i j (pt x) = lower H k i j (pt x) := by
  have he (l b : Idx) :
      A (k,l) x * (inverse H l b (pt x) * lower H b i j (pt x)) =
        inverse H l b (pt x) * A (k,l) x * lower H b i j (pt x) := by ring
  simp only [gamma, Finset.mul_sum, he]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, inverse_metric ha hu h]
  have hp := lower_normal_first hD h (perturbation ha) x i j
  simp only [sphere, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum, hp, mul_zero,
    sub_zero]

/-- The coefficients of the angular connection are symmetric in the
two differentiated slots and satisfy metric compatibility for `A`. -/
theorem levi_civita (h : Extends 2 A G) (x : Sph) (k i j : Idx) :
    gamma (G-sphere) k i j (pt x) = gamma (G-sphere) k j i (pt x) ∧
      deriv G k i j (pt x) =
        ∑ l, (A (j,l) x * gamma (G-sphere) l k i (pt x) +
          A (i,l) x * gamma (G-sphere) l k j (pt x)) := by
  have h' := h.sub extends_sphere
  have ht := perturbation ha
  refine ⟨gamma_symm hD h' ht x k i j, ?_⟩
  rw [Finset.sum_add_distrib, lower_identity hD ha hu h', lower_identity hD ha hu h',
    lower, lower, ← deriv_sub_sphere h, deriv_symm hD h' ht x k j i]
  ring

end

end NullPenrose.Uniformization.Bondi.Ambient