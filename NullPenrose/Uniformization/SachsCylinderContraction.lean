module

public import NullPenrose.Uniformization.SachsSegmentReadings

/-!
# Lower Christoffel symbols on a moving cut frame

For the curvature calculation the angular derivative of a tangent vector
has a normal component in the ambient three-space. The inverse contraction
retains its correction before the difference of second derivatives is taken.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Jet

open Gaussian.Normal (N)

variable (M : Gaussian.Raw) (y : Event)

/-- The lowered covariant derivative of c along b. Its ordinary derivative
in the ambient chart is v. -/
def lower (b c v e : Event) := M.g y v e + M.K y b c e

lemma lower_linear (b c v : Event) : IsLinearMap ℝ (lower M y b c v) :=
  ((M.g y v).toLinearMap + M.lowerForm y b c).isLinear

/-- The derivative of a Christoffel symbol on constant ambient vectors. -/
def partialK (a b c e : Event) :=
  (M.dd y a b c e + M.dd y a c b e - M.dd y a e b c) / 2

lemma partialK_difference (a b c e : Event) :
    partialK M y a b c e - partialK M y b a c e = M.naive y a b c e := by
  rw [partialK,partialK,M.dd_comm y a b,Gaussian.Raw.naive]
  ring

/-- The derivative of the lower symbol along a. -/
def second (a b c e ba ca ea cb cba : Event) :=
  M.d y a cb e + M.g y cba e + M.g y cb ea +
    partialK M y a b c e + M.K y ba c e + M.K y b ca e + M.K y b c ea

variable {M y} {T : Tetrad} (H : T.Valid M y)

include H in
lemma contraction {a b c e u v : Event}
    (hu : u.2.2 ⬝ᵥ y.2.2 = -Gaussian.inner b c)
    (hv : v.2.2 ⬝ᵥ y.2.2 = -Gaussian.inner a e) :
    T.contract (lower M y b c u) (lower M y a e v) =
      M.g y u v + M.K y a e u + M.K y b c v +
      T.contract (M.K y b c) (M.K y a e) +
      Gaussian.inner b c * M.K y a e (N y) +
      Gaussian.inner a e * M.K y b c (N y) := by
  have h₁ := H.contract_metric (M.lowerForm y b c) v
  have h₂ := H.contract_metric (M.lowerForm y a e) u
  rw [hu,neg_mul,sub_neg_eq_add] at h₂
  rw [hv,neg_mul,sub_neg_eq_add] at h₁
  unfold lower
  rw [T.contract_add,T.contract_add',T.contract_add',H.contract_pair,T.contract_symm (M.g y u)]
  change M.g y u v + T.contract (M.lowerForm y a e) (M.g y u) +
      (T.contract (M.lowerForm y b c) (M.g y v) + _) = _
  rw [h₁,h₂]
  simp only [Gaussian.Raw.lowerForm,LinearMap.coe_mk,AddHom.coe_mk]
  ring

end Cylinder.Jet

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
