module

public import NullPenrose.Uniformization.SobolevArea

/-!
# Divergence of the angular connection one-form

We raise the classical one-form by the inverse angular metric and
take the trace of its covariant derivative. The connection trace
vanishes by the determinant law, leaving a single round integration
by parts. The pointwise square and divergence therefore supply the
two weak connection terms.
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
variable {D : Gradient} {A : M} {G : Two}

abbrev One := Idx → V3 → ℝ

def vector (W : One) (x : Sph) : Fit.E3 := CK.lift (fun i => W i (pt x))

lemma vector_cont {W : One} (hW : ∀ i, Continuous (W i)) :
    Continuous (vector W) :=
  CK.lift.continuous.comp (continuous_pi fun i => (hW i).comp continuous_pt)

def asForm {W : One} (hW : ∀ i, Continuous (W i)) : OneForm :=
  ContinuousMap.toLp 2 skyMeasure ℝ (⟨vector W, vector_cont hW⟩ : Fld)

lemma asForm_ae {W : One} (hW : ∀ i, Continuous (W i)) :
    (asForm hW : Sph → Fit.E3) =ᵐ[skyMeasure] vector W :=
  ContinuousMap.coeFn_toLp skyMeasure (⟨vector W, vector_cont hW⟩ : Fld)

structure TangentForm (W : One) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (W i)
  normal : ∀ x : Sph, ∑ i, pt x i * W i (pt x) = 0

variable {W : One}

lemma TangentForm.cont (h : TangentForm W) (i : Idx) : Continuous (W i) := (h.smooth i).continuous

lemma TangentForm.inner (h : TangentForm W) (x : Sph) : inner ℝ (x:Fit.E3) (vector W x) = 0 := by
  rw [inner_eq_coordinates]
  exact h.normal x

lemma TangentForm.tangent (h : TangentForm W) : Tangent (asForm h.cont) := by
  filter_upwards [asForm_ae h.cont] with x hx
  rw [hx, h.inner]

def up (G : Two) (W : One) (i : Idx) (v : V3) : ℝ :=
  ∑ j, inverse (G-sphere) i j v * W j v

lemma up_cont (h : Extends 2 A G) (hW : TangentForm W) (i : Idx) :
    ContDiff ℝ 1 (up G W i) :=
  ContDiff.sum fun j _ =>
    (((h.sub extends_sphere).at_one.inverse_cont i j)).mul (hW.smooth j)

lemma up_normal (h : Extends 2 A G) (ha : Covariant A) (hW : TangentForm W) (x : Sph) :
    ∑ i, pt x i * up G W i (pt x) = 0 := by
  simp only [up, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, (h.sub extends_sphere).inverse_normal (perturbation ha), hW.normal]

lemma up_pair (h : Extends 2 A G) (hW : TangentForm W) (x : Sph) (v : Fit.E3) :
    ∑ i, v i * up G W i (pt x) = dualPair A x v (vector W x) := by
  have he (i : Idx) : up G W i (pt x) = ∑ j, cofactor A (i,j) x * W j (pt x) := by
    simp only [up, (h.sub extends_sphere).inverse_eq, inverseEntry_eq, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, hW.normal, mul_zero, add_zero]
  simp only [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold dualPair dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mat_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change v i * (cofactor A (i,j) x * W j (pt x)) =
    cofactor A (i,j) x * v i * W j (pt x)
  ring

/-- Covariant derivative of the vector raised from the connection one-form. -/
def derivativeUp (G : Two) (W : One) (k i : Idx) (x : Sph) : ℝ :=
  tangentD k (up G W i) (pt x) + pt x i * up G W k (pt x) +
    ∑ j, gamma (G-sphere) i k j (pt x) * up G W j (pt x)

def divergence (G : Two) (W : One) (x : Sph) : ℝ := ∑ i, derivativeUp G W i i x

theorem divergence_eq (hD : ClassicalGradient D) (h : Extends 2 A G) (ha : Covariant A)
    (hu : UnitArea A) (hW : TangentForm W) : divergence G W = roundDiv (up G W) := by
  funext x
  have hg (j : Idx) : ∑ i, gamma (G-sphere) i i j (pt x) = 0 := by
    have he (i : Idx) := gamma_symm hD (h.sub extends_sphere) (perturbation ha) x i i j
    simp only [he, gamma_trace hD h ha hu]
  have h₁ : ∑ i, ∑ j, gamma (G-sphere) i i j (pt x) * up G W j (pt x) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hg, zero_mul, Finset.sum_const_zero]
  simp only [divergence, derivativeUp, Finset.sum_add_distrib, h₁, up_normal h ha hW, add_zero,
    roundDiv]

lemma divergence_cont (hD : ClassicalGradient D) (h : Extends 2 A G) (ha : Covariant A)
    (hu : UnitArea A) (hW : TangentForm W) : Continuous (divergence G W) := by
  rw [divergence_eq hD h ha hu hW]
  exact roundDiv_cont (up_cont h hW)

theorem weak_divergence (hD : ClassicalGradient D) (h : Extends 2 A G) (ha : Covariant A)
    (hu : UnitArea A) (hW : TangentForm W) :
    WeakDivergence D A (asForm hW.cont)
      (density (integrable_of_cont (divergence_cont hD h ha hu hW))) := by
  intro f
  rw [density_apply, divergence_eq hD h ha hu hW, hD.parts f _ (up_cont h hW) (up_normal h ha hW)]
  congr 1
  apply integral_congr_ae
  filter_upwards [asForm_ae hW.cont] with x hx
  rw [hx, up_pair h hW]

lemma square_cont (A : M) (hW : TangentForm W) :
    Continuous (fun x => dualSquare A x (vector W x)) :=
  (dualPair_continuous A).comp (f := fun x : Sph => (x, vector W x, vector W x))
    (continuous_id.prodMk
    ((vector_cont hW.cont).prodMk (vector_cont hW.cont)))

lemma square_nonneg (hs : ‖A - round‖ ≤ 1/24) (hW : TangentForm W) (x : Sph) :
    0 ≤ dualSquare A x (vector W x) :=
  (by positivity : 0 ≤ ‖vector W x‖ ^ 2 / 2).trans
    (dualSquare_comparable hs (hW.inner x)).1

end

end NullPenrose.Uniformization.Bondi.Ambient