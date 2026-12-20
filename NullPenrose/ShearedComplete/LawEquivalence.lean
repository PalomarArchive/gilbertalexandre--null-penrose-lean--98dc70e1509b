module

public import NullPenrose.ShearedComplete.RotatingMomentum

/-!
# Equivalence of the connection and coframe momentum equations

Invertibility of the coframe recovers the two angular derivatives of `A` from the
mixed derivatives of `E`. The map `w ↦ cof(E)w` is injective. Thus the two-component
moving-frame equation implies the coordinate momentum equation, including the
transverse component. This converse is useful in constructing explicit data.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay

lemma P_injective {E : M2} (he : E.det ≠ 0) : Function.Injective (P E) := by
  intro w v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [P] at h0 h1
  rw [Matrix.det_fin_two] at he
  ext i
  apply mul_left_cancel₀ he
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · linear_combination E 0 0 * h0 + E 1 0 * h1
  · linear_combination E 0 1 * h0 + E 1 1 * h1

lemma mixed_inverse {E : M2} (he : E.det ≠ 0) (A : M2) (dE D : Jet) :
    mixed E A dE (fun i => (D i - A * dE i) * E⁻¹) = D := by
  funext i
  rw [mixed, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he),
    Matrix.mul_one, sub_add_cancel]

lemma derivative_P {E : ℝ → M2} {w : ℝ → Plane} {s : ℝ} {D : M2} {v : Plane}
    (hE : ∀ i j, HasDerivAt (fun t => E t i j) (D i j) s)
    (hw : ∀ i, HasDerivAt (fun t => w t i) (v i) s) (i : Fin 2) :
    HasDerivAt (fun t => P (E t) (w t) i) (P D (w s) i + P (E s) v i) s := by
  fin_cases i
  · refine (((hE 1 1).mul (hw 0)).sub ((hE 1 0).mul (hw 1))).congr_deriv ?_
    simp [P]; ring
  · refine (((hE 0 0).mul (hw 1)).sub ((hE 0 1).mul (hw 0))).congr_deriv ?_
    simp [P]; ring

lemma recover_rhs {E : ℝ → M2} {w : ℝ → Plane} {d : ℝ → Jet} {s : ℝ}
    {A : M2} {dA : Jet} {j : Plane}
    (hE : (E s).det ≠ 0) (hA : A 1 0 = A 0 1)
    (hEs : ∀ i k, HasDerivAt (fun t => E t i k) ((A * E s) i k) s)
    (hds : ∀ i k l, HasDerivAt (fun t => d t i k l) (mixed (E s) A (d s) dA i k l) s)
    (hw : ∀ i, DifferentiableAt ℝ (fun t => w t i) s)
    (h : ∀ i, HasDerivAt (fun t => L (d t) i - P (E t) (w t) i)
      (A i 0 * (L (d s) 0 + P (E s) (w s) 0) + A i 1 * (L (d s) 1 + P (E s) (w s) 1) -
        P (E s) j i) s) :
    ∀ i, HasDerivAt (fun t => w t i) (rhs (E s) A (d s) dA (w s) j i) s := by
  let v := fun i => deriv (fun t => w t i) s
  have hv : ∀ i, HasDerivAt (fun t => w t i) (v i) s := fun i => (hw i).hasDerivAt
  have heq : v = rhs (E s) A (d s) dA (w s) j := by
    apply P_injective hE
    funext i
    have hd : HasDerivAt (fun t => L (d t) i) (L (mixed (E s) A (d s) dA) i) s := by
      fin_cases i
      · exact (hds 0 1 1).sub (hds 1 1 0)
      · exact (hds 1 0 0).sub (hds 0 0 1)
    have hh := (hd.sub (derivative_P hEs hv i)).unique (h i)
    rw [L_mixed hE hA] at hh
    linarith only [hh, P_rhs (E := E s) hA (d s) dA (w s) j i]
  rw [← heq]
  exact hv

variable (N : NonzeroImpactRay) (d : ℝ → Jet) (w Jm : ℝ → Plane)

/-- The equivalent coframe equation is vector valued. A scalar identity paired with the
comparison field would lose one component when `b ≠ 0` and both where `b = 0`. -/
def VectorLaw : Prop := ∀ s, 0 < s → s ≠ N.X.T →
    (∀ i j k, DifferentiableAt ℝ (fun t => d t i j k) s) ∧
    (∀ i, DifferentiableAt ℝ (fun t => w t i) s) ∧
    ∀ i, HasDerivAt (fun t => L (d t) i - P (frame N t) (w t) i)
      (optical N s i 0 * (L (d s) 0 + P (frame N s) (w s) 0) +
       optical N s i 1 * (L (d s) 1 + P (frame N s) (w s) 1) -
       P (frame N s) (Jm s) i) s

theorem law_iff_vector : Law N d w Jm ↔ VectorLaw N d w Jm := by
  constructor
  · intro h s hs ht
    have he : (frame N s).det ≠ 0 := by rw [frame_det]; exact (Dt_pos N hs.le).ne'
    obtain ⟨_, hd, hw⟩ := h s hs ht
    exact ⟨fun i j k => (hd i j k).differentiableAt, fun i => (hw i).differentiableAt,
      hasDerivAt_difference he (optical_symm hs ht) (frame_deriv hs ht) hd hw⟩
  · intro h s hs ht
    obtain ⟨hd, hw, h⟩ := h s hs ht
    have he : (frame N s).det ≠ 0 := by rw [frame_det]; exact (Dt_pos N hs.le).ne'
    let D : Jet := fun i => Matrix.of fun j k => deriv (fun t => d t i j k) s
    let dA : Jet := fun i => (D i - optical N s * d s i) * (frame N s)⁻¹
    have hm : mixed (frame N s) (optical N s) (d s) dA = D := mixed_inverse he _ _ _
    have hp : ∀ i j k, HasDerivAt (fun t => d t i j k)
        (mixed (frame N s) (optical N s) (d s) dA i j k) s := by
      rw [hm]
      exact fun i j k => (hd i j k).hasDerivAt
    exact ⟨dA, hp, recover_rhs he (optical_symm hs ht) (frame_deriv hs ht) hp hw h⟩

end

end NullPenrose.Characteristic.Momentum
