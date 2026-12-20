module

public import NullPenrose.Uniformization.SobolevMatchedMetric

/-!
# Transporting the Levi-Civita connection at Sobolev regularity

The two connections agree in the weak sense. Their difference is
symmetric by the bracket identity, skew after lowering an index by
metric compatibility, and tangent. These three properties determine
the entire second jet of the angular map.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


namespace SkyChart

variable {p : Ex} (C : SkyChart p)

/-- The angular Christoffel correction in generator coordinates. -/
def Γ (l i j : Idx) (x : Sph) := gamma (C.G - sphere) l i j (pt x)

def transport (i j : Idx) (x : Sph) : V3 :=
  (∑ l, C.Γ l i j x • C.U l x) - pt x j • C.U i x

/-- Terms from the target conformal connection and the normal projection. -/
def correction (i j : Idx) (x : Sph) : V3 :=
  (C.U i x ⬝ᵥ C.U j x) • (C.H x - C.y x) -
    (C.H x ⬝ᵥ C.U i x) • C.U j x - (C.H x ⬝ᵥ C.U j x) • C.U i x

def rhs (i j : Idx) (x : Sph) := C.transport i j x + C.correction i j x

lemma Γ_symm (l i j : Idx) (x : Sph) : C.Γ l i j x = C.Γ l j i x := by
  let s := Sobolev.scale p
  exact (levi_civita (classical_sobolev p) C.covariant C.area C.extendsMetric x l i j).1

lemma Γ_cont (l i j : Idx) : Continuous (C.Γ l i j) := by
  let s := Sobolev.scale p
  exact ((C.extendsMetric.sub extends_sphere).gamma_cont l i j).continuous.comp continuous_pt

lemma transport_tangent (i j : Idx) (x : Sph) :
    C.y x ⬝ᵥ C.transport i j x = 0 := by
  simp only [transport, dotProduct_sub, dotProduct_sum, dotProduct_smul,
    U_tangent, smul_zero, sub_zero, Finset.sum_const_zero]

lemma rhs_normal (i j : Idx) (x : Sph) :
    C.y x ⬝ᵥ C.rhs i j x = -(C.U i x ⬝ᵥ C.U j x) := by
  simp only [rhs, dotProduct_add, transport_tangent, zero_add, correction,
    dotProduct_sub, dotProduct_smul, U_tangent,
    H_tangent, y_unit, smul_eq_mul]
  ring

lemma rhs_bracket (i j : Idx) (x : Sph) :
    C.rhs i j x - C.rhs j i x = pt x i • C.U j x - pt x j • C.U i x := by
  simp only [rhs, transport, correction, C.Γ_symm _ j i, dotProduct_comm (C.U j x) (C.U i x)]
  abel

lemma transport_dot (i j k : Idx) (x : Sph) :
    C.scale x ^ 2 * (C.transport i j x ⬝ᵥ C.U k x) =
      (∑ l, C.G k l (pt x) * C.Γ l i j x) - pt x j * C.G i k (pt x) := by
  simp only [transport, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul,
    mul_sub, Finset.mul_sum, U_metric]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_comm (C.U l x)]
    ring
  ring

lemma transport_metric (i j k : Idx) (x : Sph) :
    Sobolev.tangentD i (C.G j k) (pt x) =
      C.scale x ^ 2 * (C.transport i j x ⬝ᵥ C.U k x + C.U j x ⬝ᵥ C.transport i k x) := by
  let s := Sobolev.scale p
  have he := (levi_civita (classical_sobolev p) C.covariant C.area C.extendsMetric x i j k).2
  simp only [Ambient.deriv, Finset.sum_add_distrib, ← C.extendsMetric.eq] at he
  have hj : C.G j i (pt x) = C.G i j (pt x) := by
    rw [C.extendsMetric.eq, C.extendsMetric.eq, entry_symm C.covariant j i]
  rw [dotProduct_comm (C.U j x), mul_add, transport_dot, transport_dot]
  rw [hj] at he
  unfold Γ
  linarith only [he]

lemma correction_dot (i j k : Idx) (x : Sph) :
    C.correction i j x ⬝ᵥ C.U k x =
      (C.U i x ⬝ᵥ C.U j x) * (C.H x ⬝ᵥ C.U k x) -
        (C.H x ⬝ᵥ C.U i x) * (C.U j x ⬝ᵥ C.U k x) -
        (C.H x ⬝ᵥ C.U j x) * (C.U i x ⬝ᵥ C.U k x) := by
  simp only [correction, sub_dotProduct, smul_dotProduct, U_tangent, sub_zero, smul_eq_mul]

lemma rhs_metric (i j k : Idx) (x : Sph) :
    Sobolev.tangentD i (C.G j k) (pt x) = C.scale x ^ 2 *
      (C.rhs i j x ⬝ᵥ C.U k x + C.U j x ⬝ᵥ C.rhs i k x +
        2 * (C.H x ⬝ᵥ C.U i x) * (C.U j x ⬝ᵥ C.U k x)) := by
  rw [C.transport_metric]
  simp only [rhs, add_dotProduct, dotProduct_add, dotProduct_comm (C.U j x) (C.correction i k x),
    correction_dot, dotProduct_comm (C.U k x) (C.U j x)]
  ring

def defect (i j : Idx) (x : Sph) := C.dU i j x - C.rhs i j x

lemma defect_symm :
    ∀ᵐ x ∂skyMeasure, ∀ i j, C.defect i j x = C.defect j i x := by
  filter_upwards [C.torsion] with x hx
  intro i j
  have h := (hx i j).trans (C.rhs_bracket i j x).symm
  rw [defect, defect, sub_eq_iff_eq_add.mp h]
  abel

lemma defect_skew :
    ∀ᵐ x ∂skyMeasure, ∀ i j k,
      C.defect i j x ⬝ᵥ C.U k x + C.defect i k x ⬝ᵥ C.U j x = 0 := by
  filter_upwards [C.grad_metric] with x hx
  intro i j k
  have h := mul_left_cancel₀ (sq_pos_of_pos (C.scale_pos x)).ne'
    ((hx i j k).symm.trans (C.rhs_metric i j k x))
  rw [dotProduct_comm (C.U j x) (C.dU i k x),dotProduct_comm (C.U j x) (C.rhs i k x)] at h
  rw [defect, defect, sub_dotProduct, sub_dotProduct]
  linarith only [h]

theorem weak_connection :
    ∀ᵐ x ∂skyMeasure, ∀ i j, C.dU i j x = C.rhs i j x := by
  filter_upwards [C.defect_symm,C.defect_skew,C.grad_tangency] with x hs hk hn
  intro i j
  apply sub_eq_zero.mp
  change C.defect i j x = 0
  refine C.ext x ?_ (fun k => ?_)
  · rw [defect, dotProduct_sub, hn, rhs_normal, sub_self]
  have h₁ := hk i j k
  have h₂ := hk j i k
  have h₃ := hk k i j
  rw [hs j i] at h₂
  rw [hs k i,hs k j] at h₃
  linarith only [h₁,h₂,h₃]

end SkyChart

end

end NullPenrose.Uniformization.Bondi.Luminosity
