module

public import NullPenrose.Uniformization.BondiTiltedRadius
public import NullPenrose.Uniformization.SkyRadialJacobian

/-!
# Area gauge and the inverse metric on a graph

In two dimensions the adjugate depends linearly on the metric. This
identifies the inverse metric on every unit-area graph from the
ambient perturbation of the round metric. The boost drift is the
negative gradient of the logarithmic graph radius.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

def trace3 : End3 →L[ℝ] ℝ :=
  ∑ i, (CK.coord i).comp (ContinuousLinearMap.apply ℝ V3 (basis i))

lemma trace3_apply (A : End3) : trace3 A = ∑ i : Fin 3, A (Pi.single i 1) i := by
  rw [trace3, sum_apply]
  rfl

lemma trace3_frame {u v x : V3} {A : End3} (F : Frame u v x) (he : A x = 0) :
    trace3 A = A u ⬝ᵥ u + A v ⬝ᵥ v := by
  rw [trace3_apply, F.trace_eq, he, zero_dotProduct, add_zero]

/-- Negative adjugate on the tangent plane. -/
def correction : End3 →L[ℝ] End3 :=
  ContinuousLinearMap.id ℝ End3 - trace3.smulRight (ContinuousLinearMap.id ℝ V3)

lemma correction_apply (A : End3) (u : V3) :
    correction A u = A u - trace3 A • u := rfl

lemma correction_tracefree {A : End3} (h : trace3 A = 0) : correction A = A := by
  ext1 u
  rw [correction_apply, h, zero_smul, sub_zero]

def reciprocal (A : End3) := ContinuousLinearMap.id ℝ V3 - correction A

lemma reciprocal_apply (A : End3) (u : V3) :
    reciprocal A u = u - correction A u := rfl

section Metric

variable {α : Exponent} [S : FunctionScale α]
variable {A : M} {x : Sph} {B : End3}

lemma reciprocal_metric (h : B = mat (A-round) x) {u : V3} (hu : pt x ⬝ᵥ u = 0) :
    reciprocal B u = mat (cofactor A) x u := by
  have ht : trace3 B = Sky.tr (A-round) x := by rw [h, trace3_apply, tr_apply]; rfl
  rw [reciprocal_apply, correction_apply, ht, trace_sub_round, h, mat_sub, sub_apply, mat_round,
    cofactor_mat, project_eq hu]
  module

lemma reciprocal_inverse (ha : Covariant A) (hd : UnitArea A)
    (h : B = mat (A-round) x) (u : V3) : reciprocal B (mat A x u) = project (pt x) u := by
  rw [reciprocal_metric h (by rw [dotProduct_comm, tangential ha]), cofactor_inverse ha hd]

end Metric

variable (O : Observer)

lemma level_gradient {x : V3} (hx : x ⬝ᵥ x = 1) {t : ℝ} (ht : 0 < t) :
    tgrad (fun y => Real.log (level O t y)) x = - O.b x := by
  obtain ⟨u,v,F⟩ := CK.frame_at hx
  have hd := ((level_smooth O t).differentiable (by norm_num) x).hasFDerivAt.log
    (level_positive O ht x).ne'
  let L := fun y => Real.log (level O t y)
  have he {w : V3} (hw : w ⬝ᵥ x = 0) : tgrad L x ⬝ᵥ w = (-O.b x) ⬝ᵥ w := by
    rw [tgrad, tproj_dot_tan hw]
    rw [grad_dot]
    unfold L
    rw [hd.fderiv, smul_apply, level_derivative O hx hw, neg_dotProduct, smul_eq_mul]
    field_simp [(level_positive O ht x).ne']
  change tgrad L x = _
  conv_lhs => rw [F.decomp (tgrad L x)]
  conv_rhs => rw [F.decomp (-O.b x)]
  rw [he F.hux, he F.hvx, tgrad_tan _ _ hx,
    show (- O.b x) ⬝ᵥ x = 0 by rw [neg_dotProduct, O.btan hx, neg_zero]]

lemma div_gradient (θ φ : ℝ) :
    divS O.b θ φ = 1 / (O.f (nVec θ φ))^2 - 1 :=
  Boost.div_drift O.unit O.t θ φ

/-- With the fixed area form, the Laplacian of the logarithmic
radius is the round divergence of this contravariant field. -/
def radialFlux (A : ℝ × V3 → End3) (t : ℝ) (x : V3) :=
  reciprocal (graph O A t x) (-O.b x)

lemma flux_metric {α : Exponent} [S : FunctionScale α]
    {A : ℝ × V3 → End3} {g : ℝ → M} {x : Sph} {t : ℝ} (ht : 0 < t)
    (hA : graph O A t (pt x) = mat (g (level O t (pt x)) - round) x) :
    radialFlux O A t (pt x) = mat (cofactor (g (level O t (pt x)))) x
      (tgrad (fun y => Real.log (level O t y)) (pt x)) := by
  rw [level_gradient O (pt_dot_self x) ht, radialFlux,
    reciprocal_metric hA (by rw [dotProduct_comm, neg_dotProduct, O.btan (pt_dot_self x), neg_zero])]

end Rest

end NullPenrose.Uniformization.Bondi
