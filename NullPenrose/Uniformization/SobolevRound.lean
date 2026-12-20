module

public import NullPenrose.Uniformization.SobolevCurvature

/-!
# Round angular metric

For vanishing metric perturbation the connection correction vanishes,
the curvature is one, and the induced weak curvature defect is zero.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi.Ambient

noncomputable section

open MeasureTheory Filter Topology
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Sobolev

variable {α : Exponent} [S : FunctionScale α]
variable {D : Gradient}

lemma extends_zero {n : WithTop ℕ∞} : Extends n 0 0 :=
  ⟨fun _ _ => contDiff_const, fun _ _ _ => rfl⟩

lemma gamma_zero : gamma 0 = 0 := by
  funext l i j v
  simp [gamma, lower, deriv, tangentD]

lemma ricci_zero : ricci 0 = sphere := by
  funext i j v
  simp [ricci, gamma_zero, deriv3, ricciSquare, tangentD]

theorem gauss_zero (x : Sph) : gauss 0 x = 1 := by
  rw [gauss, ricci_zero]
  have he (i j : Idx) : inverse 0 i j (pt x) = if i = j then 1 else 0 := by
    simp [inverse, adj]
  simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, sphere, Finset.sum_sub_distrib]
  rw [show ∑ i, pt x i * pt x i = 1 from pt_dot_self x]
  norm_num [Idx]

theorem weak_curvature_round (hD : ClassicalGradient D) : WeakCurvature D round 0 := by
  have h : Extends 2 (round-round) 0 := by rw [sub_self]; exact extends_zero
  have he := weak_curvature_formula hD round_covariant h
  have hz : density (gauss_defect_integrable hD h (perturbation round_covariant)) = 0 := by
    ext f
    simp [density_apply, gauss_zero]
  rwa [hz] at he

end

end NullPenrose.Uniformization.Bondi.Ambient