module

public import NullPenrose.Uniformization.SachsCylinderProjection

/-!
# Iterating the physical connection in components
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

namespace Cylinder.Foliation

open Jet
open Sachs.Metric (Dir Label)

variable {D : Cylinder} {a r : ℝ} {X : Fields} {L : D.Foliation a}

variable (L X)

/-- Product rule in the null frame. The last three entries are
the coefficients of a tangent vector in the embedded sky. -/
def nabla (A : Dir) (F : ℝ → Sph → Event) (r : ℝ) (x : Sph) : Event :=
  let v := F r x
  let Y := L.move X A .out r x
  let N := L.move X A .inward r x
  let T := fun i => L.move X A (.axis i) r x
  (Sachs.Metric.delta A (fun t y => (F t y).1) r x +
      v.1 * Y.1 + v.2.1 * N.1 + ∑ i, v.2.2 i * (T i).1,
   Sachs.Metric.delta A (fun t y => (F t y).2.1) r x +
      v.1 * Y.2.1 + v.2.1 * N.2.1 + ∑ i, v.2.2 i * (T i).2.1,
   fun l => Sachs.Metric.delta A (fun t y => (F t y).2.2 l) r x + Sachs.Metric.correction A x v.2.2 l +
      v.1 * Y.2.2 l + v.2.1 * N.2.2 l + ∑ i, v.2.2 i * (T i).2.2 l)

def adjust (A B : Dir) (C : Label) (r : ℝ) (x : Sph) : Event :=
  match A, B with
  | some i, some j =>
    pt x i • L.move X (some j) C r x - pt x j • L.move X (some i) C r x
  | _, _ => 0

def R (A B : Dir) (C : Label) (r : ℝ) (x : Sph) : Event :=
  L.nabla X A (L.move X B C) r x - L.nabla X B (L.move X A C) r x - L.adjust X A B C r x

/-- Null trace of the Riemann tensor. -/
def ricciLL (r : ℝ) (x : Sph) :=
  ∑ i, (L.R X (some i) none .out r x).2.2 i

/-- Mixed null trace. The generator coefficient incorporates the
minus sign in the inverse metric of the null pair. -/
def ricciLA (r : ℝ) (x : Sph) (i : Idx) :=
  (∑ j, (L.R X (some j) (some i) .out r x).2.2 j) + (L.R X none (some i) .out r x).1

def screenRic (r : ℝ) (x : Sph) (j k : Idx) :=
  ∑ i, (L.R X (some i) (some j) (.axis k) r x).2.2 i

/-- The Einstein component on the null pair equals half the screen
trace of the spacetime Ricci tensor. -/
def einsteinLN (r : ℝ) (x : Sph) :=
  (∑ i, (L.R X none (some i) .inward r x).2.2 i) +
    (∑ j, ∑ k, (product X).qInv r x j k * L.screenRic X r x j k) / 2


lemma nabla_eq (A : Dir) (F : ℝ → Sph → Event) (r : ℝ) (x : Sph) :
    L.nabla X A F r x =
      diffFrame A F r x + combine (F r x) (fun B => L.move X A B r x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [nabla,diffFrame,combine,Prod.fst_sum,add_assoc]
  · simp [nabla,diffFrame,combine,Prod.snd_sum,Prod.fst_sum,add_assoc]
  funext i
  simp [nabla,diffFrame,combine,Prod.snd_sum,Finset.sum_apply,add_assoc]

def iterate (T : Tetrad) (A B : Dir) (C : Label) (r : ℝ) (x : Sph) (E : Label) :=
  d (dir A) (L.lowerFrame B C E) (r,pt x) -
    T.contract (form D.M L.chart (dir B) (L.frame C) (r,pt x))
      (form D.M L.chart (dir A) (L.frame E) (r,pt x))

variable {L X}

namespace Physical

variable (H : L.Physical X) (hr : a < r) {x : Sph} {T : Tetrad}
    (ht : T.Valid D.M (L.chart (r,pt x)))

include H hr ht in
lemma iterate_eq (A B : Dir) (C : Label) :
    upper X r x (L.iterate T A B C r x) = L.nabla X A (L.move X B C) r x := by
  have he := funext (H.lower_rate hr ht A B C)
  rw [show L.iterate T A B C r x = _ from he,nabla_eq]
  rw [show ∀ f g : Label → ℝ, upper X r x (fun i => f i + g i) =
    upper X r x f + upper X r x g from fun f g => map_add _ f g]
  rw [H.upper_metric hr,H.move_rate hr]
  exact congrArg (_ + ·) (upper_combine X r x (L.move X B C r x)
    (fun i j => L.lowerFrame A i j (r,pt x)))

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
