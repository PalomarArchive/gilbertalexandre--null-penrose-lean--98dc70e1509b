module

public import NullPenrose.Uniformization.BondiOpticalDecay
public import NullPenrose.Uniformization.SobolevEvolution

/-!
# Smooth luminosity data and the rest sky

A profile satisfying the luminosity equations and the differentiated
orders at infinity supplies all inputs of the pointwise graph
calculation. Both the vanishing leading trace and the lapse bound
follow from the original fields.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

open Luminosity Ambient NullPenrose.Potential.Schauder

namespace Smooth

def matrix : (Idx → Idx → ℝ) →L[ℝ] End3 :=
  LinearMap.toContinuousLinearMap
    { toFun T := ContinuousLinearMap.pi fun i => dotLV (fun j => T j i)
      map_add' := by
        intro B C
        ext u i
        change ((fun j => B j i + C j i) ⬝ᵥ u) =
          ((fun j => B j i) ⬝ᵥ u) + ((fun j => C j i) ⬝ᵥ u)
        exact add_dotProduct _ _ _
      map_smul' := by
        intro c B
        ext u i
        change ((fun j => c • B j i) ⬝ᵥ u) = c • ((fun j => B j i) ⬝ᵥ u)
        simp only [dotProduct, smul_eq_mul, Finset.mul_sum, mul_assoc] }

def deviation (X : Fields) (y : ℝ × V3) :=
  matrix (fun i j => (X.g i j).val y - sphere i j y.2)

lemma deviation_smooth (X : Fields) : ContDiff ℝ ∞ (deviation X) := by
  refine matrix.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    (X.g i j).smooth.sub ?_)
  unfold sphere
  fun_prop

lemma deviation_eq (X : Fields) (p : Ex) (r : ℝ) (x : Sph) :
    deviation X (r,pt x) =
      @Sky.mat (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r - sphereAt p) x := by
  let s := Sobolev.scale p
  ext u i
  change ∑ j, ((X.g j i).atPoint r x - sphere j i (pt x)) * u j = _
  rw [mat_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd := (X.g.sky_extends p r).sub extends_sphere
  exact congrArg (· * u j) (hd.eq j i x)

lemma deviation_derivative (X : Fields) (p : Ex) (r : ℝ) (x : Sph) :
    fderiv ℝ (deviation X) (r,pt x) (1,0) =
      @Sky.mat (Sobolev.alpha p) (Sobolev.scale p) (X.g.dot.sky p r) x := by
  let s := Sobolev.scale p
  have hh : HasDerivAt (fun t => (t,pt x)) (1,0) r :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hd : HasDerivAt (fun t => deviation X (t,pt x))
      (fderiv ℝ (deviation X) (r,pt x) (1,0)) r :=
    ((deviation_smooth X).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hh
  apply hd.unique
  simp_rw [deviation_eq X p]
  exact (matL x).hasFDerivAt.comp_hasDerivAt r ((X.g.sky_deriv p r).sub_const (sphereAt p))

def connection (X : Fields) (y : ℝ × V3) : V3 := fun i => (X.w i).val y

/-- Differentiated asymptotic orders on the original luminosity
fields. Only the first angular jet and the leading radial terms
are used. The pressure expansion is uniform over the sky. -/
structure Orders (X : Fields) where
  H : V3 → End3
  W : V3 → V3
  m : C(Sph,ℝ)
  smooth : ∀ x : Sph, DifferentiableAt ℝ H (pt x)
  metric : ∀ x : Sph, Tendsto (fun r : ℝ => r • deviation X (r,pt x)) atTop (𝓝 (H (pt x)))
  angular : ∀ x : Sph, ∀ u : V3, u ⬝ᵥ pt x = 0 →
    Tendsto (fun r : ℝ => r • fderiv ℝ (deviation X) (r,pt x) (0,u)) atTop
      (𝓝 (fderiv ℝ H (pt x) u))
  radial : ∀ x : Sph, Tendsto
    (fun r : ℝ => r^2 • fderiv ℝ (deviation X) (r,pt x) (1,0)) atTop (𝓝 (-H (pt x)))
  connection_order : ∀ x : Sph, Tendsto (fun r : ℝ => r • connection X (r,pt x))
    atTop (𝓝 (W (pt x)))
  mixed : ∀ x : Sph, ∀ u : V3, u ⬝ᵥ pt x = 0 →
    2 * (W (pt x) ⬝ᵥ u) = tensorDiv H (pt x) u
  pressure : Tendsto X.z.continuousMap atTop (𝓝 ((2:ℝ) • m))
  matter_out : ∀ x : Sph, Decays 4 (fun r => X.j.atPoint r x)
  matter_in : ∀ x : Sph, Decays 4 (fun r => X.e.atPoint r x)

namespace Orders
variable {X : Fields} (Y : Orders X) {p : Ex} {a : ℝ}

lemma firstOrder (x : Sph) : FirstOrder (amplitude (deviation X)) Y.H (pt x) :=
  amplitude_firstOrder (.of_forall fun _ =>
    (deviation_smooth X).differentiable (by simp) _) (Y.smooth x) (Y.metric x)
    (Y.angular x) (Y.radial x)

lemma pressure_limit (x : Sph) : Tendsto (fun r => X.z.atPoint r x) atTop (𝓝 (2 * Y.m x)) :=
  (ContinuousMap.tendsto_iff_tendstoUniformly.mp Y.pressure).tendsto_at x

variable (h : X.Solves p a)
include h

lemma tangent (x : Sph) : Y.H (pt x) (pt x) = 0 := by
  let s := Sobolev.scale p
  apply derivative_tangent (A := fun r => deviation X (r,pt x))
    (g := X.g.sky p) (Y.metric x)
  filter_upwards [eventually_gt_atTop a] with r hr
  exact ⟨deviation_eq X p r x, h.covariant hr⟩

lemma tracefree (x : Sph) : trace3 (Y.H (pt x)) = 0 := by
  let s := Sobolev.scale p
  apply derivative_tracefree (A := fun r => deviation X (r,pt x))
    (x := x) (g := X.g.sky p) (Y.metric x)
  filter_upwards [eventually_gt_atTop a] with r hr
  exact ⟨deviation_eq X p r x, h.covariant hr, h.unit_area hr⟩

include Y in
theorem nonaffinity (x : Sph) : Decays 3 (fun r => X.kappa r (pt x)) := by
  let s := Sobolev.scale p
  have hl := shear_limit (A := fun r => deviation X (r,pt x))
    (dA := fun r => fderiv ℝ (deviation X) (r,pt x) (1,0)) (Y.metric x) (Y.radial x)
  refine lapse_decay hl (Y.matter_out x) ?_
  filter_upwards [eventually_gt_atTop a] with r hr
  rw [deviation_eq X p, deviation_derivative X p]
  change X.kappa r (pt x) = r / 2 * (quadratic
    (optical (mat (X.g.sky p r - round) x) (mat (X.g.dot.sky p r) x)) + 2 * X.j.atPoint r x)
  rw [optical_mat (h.deriv_covariant hr), quadratic, trace3_comp, Fields.kappa,
    traceSq_eq (X.g.sky_extends p r) (X.g.dot.sky_extends p r).at_one (h.deriv_covariant hr)]
  rfl

def expansion (Y : Orders X) (h : X.Solves p a) : Expansion where
  A := deviation X
  H := Y.H
  w := connection X
  W := Y.W
  κ := Function.uncurry X.kappa
  p := X.pressure.val
  m := Y.m
  tensor := Y.firstOrder
  tangent := Y.tangent h
  tf := Y.tracefree h
  connection := Y.connection_order
  mixed := Y.mixed
  lapse x := (Y.nonaffinity h x).lower
  pressure := Y.pressure_limit
  integrable := integrable_of_cont Y.m.continuous

end Orders

end Smooth

end Rest

end NullPenrose.Uniformization.Bondi
