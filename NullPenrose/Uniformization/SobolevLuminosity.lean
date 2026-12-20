module

public import NullPenrose.Uniformization.SobolevProfiles

/-!
# Classical luminosity equations

The data are smooth scalar coefficients in generator labels. The
connection, curvature, squared one-form norms, shear divergence and
nonaffinity are calculated directly from these coefficients. The
equations below are pointwise, and the energy uses the ordinary
first-order Sobolev norm.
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

section Geometry

variable {α : Exponent} [S : FunctionScale α]
variable {A B : M} {G L : Two}

lemma covariant_of_entries (h : Extends 2 A G)
    (hs : ∀ (x : Sph) i j, G i j (pt x) = G j i (pt x))
    (hn : ∀ (x : Sph) j, ∑ i, pt x i * G i j (pt x) = 0) : Covariant A := by
  constructor
  · intro x
    funext j
    simp only [mat_apply, Pi.zero_apply, ← h.eq, mul_comm (G _ _ _), hn]
  intro x u v
  simp only [dotProduct, mat_apply, ← h.eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs]
  ring

lemma unit_area_of_entries (h : Extends 2 A G) (ha : Covariant A)
    (hu : ∀ x : Sph, det2 G (pt x) = 2) : UnitArea A := by
  intro x u v F
  have he (i j : Idx) : G i j (pt x) * G i j (pt x) = A (j,i) x * A (i,j) x := by
    rw [h.eq, entry_symm ha i j]
  have hr : mixedDet A A x = 2 := by
    have ht := hu x
    simp only [det2, he] at ht
    simp only [Finset.sum_sub_distrib, h.eq, ← Finset.mul_sum, ← Finset.sum_mul] at ht
    simpa only [mixedDet, tensorComp, Sky.tr, Fin.sum_univ_three, Scalar.sub_apply,
      Scalar.mul_apply, Scalar.add_apply] using ht
  rw [mixedDet_frame ha ha F] at hr
  linarith only [hr]

/-- Trace of the square of the mixed shear. -/
def traceSq (G L : Two) (v : V3) : ℝ :=
  ∑ i, ∑ j, (Ambient.raise (G-sphere) L i j v / 2) * (Ambient.raise (G-sphere) L j i v / 2)

lemma traceSq_cont (h : Extends 2 A G) (hL : Extends 1 B L) :
    ContDiff ℝ 1 (traceSq G L) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((raise_cont (h.sub extends_sphere) hL i j).div_const _).mul
      ((raise_cont (h.sub extends_sphere) hL j i).div_const _)

lemma traceSq_eq (h : Extends 2 A G) (hL : Extends 1 B L) (hb : Covariant B) (x : Sph) :
    traceSq G L (pt x) = shearSq A B x := by
  simp only [traceSq, raise_shear h hL hb, shearSq, tensorComp, Sky.tr, Fin.sum_univ_three,
    Scalar.mul_apply, Scalar.add_apply]

end Geometry

/-- Smooth angular metric, connection one-form, incoming expansion
and the three matter components in fixed luminosity labels. -/
structure Fields where
  g : Tensor
  w : Form
  pressure : Coeff
  j : Coeff
  e : Coeff
  J : Form

namespace Fields

variable (X : Fields)

def z : Coeff := ⟨fun y => y.1 ^ 2 * X.pressure.val y + y.1,
  ((contDiff_fst.pow 2).mul X.pressure.smooth).add contDiff_fst⟩

def kappa (r : ℝ) (v : V3) : ℝ :=
  (r/2) * (traceSq (X.g.atRadius r) (X.g.dot.atRadius r) v + 2 * X.j.atRadius r v)

def square (W : Form) (r : ℝ) (x : Sph) : ℝ :=
  ∑ i, (W i).atPoint r x * up (X.g.atRadius r) (W.atRadius r) i (pt x)

def curvature (r : ℝ) := gauss (X.g.atRadius r - sphere)

def div (r : ℝ) := divergence (X.g.atRadius r) (X.w.atRadius r)

def divShear (r : ℝ) := shearDiv (X.g.atRadius r) (X.g.dot.atRadius r)

def aspect (τ r : ℝ) (x : Sph) :=
  X.z.atPoint r x + r * (X.curvature r x - 1 + X.div r x + τ * X.square X.w r x)

lemma kappa_cont (p : Ex) (r : ℝ) : ContDiff ℝ 1 (X.kappa r) := by
  let s := Sobolev.scale p
  exact contDiff_const.mul
    ((traceSq_cont (X.g.sky_extends p r) (X.g.dot.sky_extends p r).at_one).add
      (contDiff_const.mul ((X.j.regular r).of_le (by simp))))

lemma square_eq (p : Ex) {W : Form} {r : ℝ} (hw : TangentForm (W.atRadius r)) (x : Sph) :
    X.square W r x = @dualSquare (Sobolev.alpha p) (Sobolev.scale p)
      (X.g.sky p r) x (vector (W.atRadius r) x) := by
  let s := Sobolev.scale p
  exact up_pair (X.g.sky_extends p r) hw x (vector (W.atRadius r) x)

/-- Pointwise constraints and the three weighted integrals on a luminosity end.
The determinant condition is twice the tangential determinant in ambient indices. -/
structure Solves (p : Ex) (a : ℝ) : Prop where
  positive : 0 < a
  symm : ∀ r > a, ∀ x : Sph, ∀ i j, (X.g i j).atPoint r x = (X.g j i).atPoint r x
  normal : ∀ r > a, ∀ x : Sph, ∀ j, ∑ i, pt x i * (X.g i j).atPoint r x = 0
  determinant : ∀ r > a, ∀ x : Sph, det2 (X.g.atRadius r) (pt x) = 2
  tangent : ∀ r > a, ∀ x : Sph, ∑ i, pt x i * (X.w i).atPoint r x = 0
  mixed : ∀ r > a, ∀ x : Sph, ∑ i, pt x i * (X.J i).atPoint r x = 0
  outgoing : ∀ r > a, ∀ x, 0 ≤ X.j.atPoint r x
  incoming : ∀ r > a, ∀ x, 0 ≤ X.e.atPoint r x
  cone : ∀ r > a, ∀ x, X.square X.J r x ≤ 4 * r ^ 2 * (X.j.atPoint r x * X.e.atPoint r x)
  distribution : ∀ i j (φ : Fit.E3 → ℝ), ContDiff ℝ ∞ φ →
    Tendsto (fun r => ∫ x : Sph,
      ((X.g i j).atPoint r x - sphere i j (pt x)) * φ (x:Fit.E3) ∂skyMeasure) atTop (𝓝 0)
  metric_energy : IntegrableOn (fun r => r ^ 2 * X.g.dot.size p r ^ 2) (Ioi a)
  flux_energy : IntegrableOn (fun r => r ^ 2 * X.j.size p r) (Ioi a)
  incoming_energy : IntegrableOn (fun r => r ^ 2 * ∫ x, ‖X.e.atPoint r x‖ ∂skyMeasure) (Ioi a)
  connection : ∀ r > a, ∀ x : Sph, ∀ i,
    2 * r * (X.w i).atPoint r x + r ^ 2 * (X.w.dot i).atPoint r x =
      r ^ 2 * (-X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) +
        (X.J i).atPoint r x)
  luminosity : ∀ r > a, ∀ x : Sph,
    X.z.dot.atPoint r x + X.kappa r (pt x) * X.z.atPoint r x =
      1 - X.curvature r x + X.div r x + X.square X.w r x + r * X.kappa r (pt x) +
        r ^ 2 * X.e.atPoint r x

end Fields

end

end NullPenrose.Uniformization.Bondi.Luminosity
