module

public import NullPenrose.Uniformization.BondiCoulombModel
public import NullPenrose.Uniformization.SobolevRound

/-!
# Luminosity equations of the static charged metric

The pressure aspect is exactly twice the mass less the Coulomb
potential. Its derivative supplies the full incoming energy.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff

namespace Sachs
namespace Coulomb

open Real Rest Rest.Affine


namespace Model

variable (D : Model)

lemma zero_at (r : ℝ) (x : Sph) : zero.atPoint r x = 0 := rfl

lemma zero_dot (r : ℝ) (x : Sph) : zero.dot.atPoint r x = 0 :=
  (zero.point_deriv r x).unique (hasDerivAt_const _ _)

lemma metric_at (r : ℝ) : D.fields.g.atRadius r = Ambient.sphere := rfl

lemma metric_dot (r : ℝ) : D.fields.g.dot.atRadius r = 0 := by
  funext i j y
  exact (Sobolev.slice_hasDeriv (D.fields.g i j).smooth r y).unique
    (hasDerivAt_const _ (Ambient.sphere i j y))

lemma zero_raise (H : Two) : Ambient.raise H 0 = 0 := by
  funext i j x
  simp [Ambient.raise]

lemma kappa (r : ℝ) : D.fields.kappa r = 0 := by
  funext y
  rw [Fields.kappa,D.metric_dot]
  change r/2 * (traceSq _ 0 y + 2 * 0) = 0
  simp [traceSq,zero_raise]

lemma shear (r : ℝ) : D.fields.divShear r = 0 := by
  funext i x
  rw [Fields.divShear,D.metric_dot]
  simp [shearDiv,shapeDerivative,zero_raise,Ambient.deriv,Sobolev.tangentD]

lemma curvature (r : ℝ) (x : Sph) : D.fields.curvature r x = 1 := by
  rw [Fields.curvature,D.metric_at,sub_self,gauss_zero]

lemma square_zero (r : ℝ) (x : Sph) :
    D.fields.square (fun _ => zero) r x = 0 := by simp [Fields.square,zero_at]

lemma z_diff {r : ℝ} (hr : D.a < r) (x : Sph) :
    D.fields.z.dot.atPoint r x = D.Q^2 / r^2 := by
  have hr' := D.positive.trans hr
  have hd : HasDerivAt (fun t => 2*D.m-D.Q^2/t) (D.Q^2/r^2) r := by
    refine ((((hasDerivAt_const r (D.Q^2)).div (hasDerivAt_id' r) hr'.ne').const_sub (2*D.m))).congr_deriv ?_
    ring
  exact (D.fields.z.point_deriv r x).unique (hd.congr_of_eventuallyEq
    ((lt_mem_nhds hr).mono fun t ht => D.z_eq ht.le (pt x)))


lemma up_zero (H : Two) : Ambient.up H 0 = 0 := by
  funext i x
  simp [Ambient.up]

lemma divergence_zero (r : ℝ) (x : Sph) : D.fields.div r x = 0 := by
  change Ambient.divergence _ 0 x = 0
  simp [Ambient.divergence,Ambient.derivativeUp,up_zero,Sobolev.tangentD]

theorem solves (p : Ex) : D.fields.Solves p D.a := by
  apply D.profiles.solves p D.positive
  · intro r hr x
    have hv := D.regular.cut hr x
    refine ⟨hv.symmetric,hv.normal,hv.area,?_,?_,le_rfl,?_,?_⟩
    · change ∑ i, pt x i * zero.atPoint r x = 0
      simp [zero_at]
    · change ∑ i, pt x i * zero.atPoint r x = 0
      simp [zero_at]
    · exact div_nonneg (sq_nonneg _) (by positivity)
    change D.fields.square (fun _ => zero) r x ≤ 4 * r ^ 2 * (0 * _)
    simp [D.square_zero]
  · intro r _ x i
    rw [D.shear,D.kappa]
    change 2 * r * zero.atPoint r x + r^2 * zero.dot.atPoint r x =
      r^2 * (-0 + Sobolev.tangentD i 0 (pt x) + zero.atPoint r x)
    simp [Sobolev.tangentD,zero_at,zero_dot]
  intro r hr x
  rw [D.z_diff hr,D.kappa,D.curvature,D.divergence_zero]
  change _ + 0 * _ = 1-1+0+D.fields.square (fun _ => zero) r x+r*0+r^2*D.energy r
  rw [D.square_zero,energy,D.radius_eq hr.le]
  have hr' := D.positive.trans hr
  field_simp
  ring

theorem coordinates : D.metric.profiles.Coordinates D.fields D.a where
  tangent := by
    intro r _ x
    change ∑ i, pt x i * zero.atPoint r x = 0
    simp [zero_at]
  lapse := by
    intro r _ x
    rw [D.kappa,Pi.zero_apply,zero_mul]
    exact (D.metric.profiles.Q.point_deriv r x).unique (hasDerivAt_const _ 1)
  shift := by
    intro r _ x i
    change r^2 * ∑ j, (D.fields.g j i).atPoint r x * zero.dot.atPoint r x =
      2 * 1 * zero.atPoint r x - Sobolev.tangentD i (fun _ => 1) (pt x)
    simp [zero_dot,zero_at,Sobolev.tangentD]
  expansion := by
    intro r hr x
    change 1 * D.pressure r = Sobolev.roundDiv 0 x - D.V r/r^2
    rw [pressure,V,D.radius_eq hr.le]
    simp only [Sobolev.roundDiv,Sobolev.tangentD,Pi.zero_apply,fderiv_zero,zero_apply,
      Finset.sum_const_zero,one_mul]
    have hr' := D.positive.trans hr
    field_simp
    ring

theorem restriction : D.metric.Restriction D.fields D.a :=
  Metric.Canonical.of_coordinates D.regular rfl D.coordinates (D.solves ⟨3,by norm_num⟩)


theorem normalized : D.metric.profiles.Normalized := by
  constructor
  · change Tendsto (fun _ : ℝ => ∫ _ : Sph, ‖(1:ℝ)-1‖ ∂skyMeasure) atTop (𝓝 0)
    simp
  change Tendsto (fun _ : ℝ => ∫ _ : Sph, ‖(0:Fit.E3)‖ ∂skyMeasure) atTop (𝓝 0)
  simp

lemma direction_average :
    (∫ x : Sph, (x:Fit.E3) ∂skyMeasure) = 0 := by
  have hi : Integrable (fun x : Sph => (x:Fit.E3)) skyMeasure :=
    integrable_of_cont continuous_subtype_val
  ext i
  change EuclideanSpace.proj i (∫ x : Sph, (x:Fit.E3) ∂skyMeasure) = 0
  rw [← (EuclideanSpace.proj i).integral_comp_comm hi]
  let p : Ex := ⟨3,by norm_num⟩
  let _ := Sobolev.scale p
  let G := Sobolev.bondiGradient p
  have h := G.parts 1 i
  simp only [G.constant, Scalar.one_apply, mul_one, integral_const_mul] at h
  simp at h
  simpa [pt] using h

lemma limit_mass : Rest.momentum D.profiles.mass = (D.m,0) := by
  have hu : (D.profiles.mass : Sph → ℝ) = fun _ => D.m := by
    funext x
    change (2:ℝ)⁻¹ * (2*D.m-D.Q^2*0) = _
    ring
  rw [hu,Rest.components (integrable_const D.m),integral_const,probReal_univ,one_smul,
    integral_smul,direction_average,smul_zero]

end Model

end Coulomb
end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
