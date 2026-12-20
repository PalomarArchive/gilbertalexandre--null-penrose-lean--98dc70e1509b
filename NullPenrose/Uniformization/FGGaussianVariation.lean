module

public import NullPenrose.Uniformization.FGGaussianTrace
public import NullPenrose.Uniformization.FGGaussianCovariant

/-!
# First variation across a Gaussian junction

A normal field need only agree after transport on the cut itself. Its
angular derivatives agree there by tangential differentiation. The
earlier trace formula identifies the FG mean with the round trace of
the original Gaussian second fundamental form.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


open SmoothSky
variable {A : Data} {B : A.Atlas} {z : ℝ}
  {S : Source} {O : Observer} {G : A.GeneratorFlow 5} {K : Source.Cut}

namespace Source.Cut

variable (K : Cut) (M : Raw) (f : V3 → V3) (Y : V3 → Event)

def covariant (x u : V3) (d : Event) : ℝ :=
  M.g (K.map f x) (fderiv ℝ Y x u) d + M.K (K.map f x) (K.vector f x u) (Y x) d

def form (x u v : V3) : ℝ := K.covariant M f Y x u (K.vector f x v)

lemma form_left (x v : V3) : IsLinearMap ℝ (fun u => K.form M f Y x u v) := by
  constructor
  · intro a b
    simp only [form,covariant,vector,map_add,add_apply,Tetrad.k_add]
    ring
  · intro c a
    simp only [form,covariant,vector,map_smul,smul_apply,smul_eq_mul,Tetrad.k_smul]
    ring

lemma form_right (x u : V3) : IsLinearMap ℝ (K.form M f Y x u) := by
  constructor
  · intro a b
    simp only [form,covariant,vector,map_add,Raw.K,Raw.d,add_apply]
    ring
  · intro c a
    simp only [form,covariant,vector,map_smul,smul_apply,smul_eq_mul,Raw.K,Raw.d]
    ring

end Source.Cut

namespace Change.Isometry

lemma second {M : Raw} {P : Change} {p : X} {W : X → Cyl}
    (e : P.Isometry A M (A.atGraph p)) (h : RegularPoint A p)
    (hw : DifferentiableAt ℝ W p) (ht : Tan p.2 (W p)) (i j : Fin 3) :
    A.second W p i j = (A.pairing W p (dir i p) (A.test j p) +
      A.pairing W p (dir j p) (A.test i p)) / 2 := by
  have he (k : Fin 3) : Tan p.2 (A.test k p) :=
    (dotProduct_comm _ _).trans (by
      obtain ⟨x,hx⟩ := SmoothSky.of_sphere h.sphere
      change p.2 ⬝ᵥ CK.project p.2 (axis k) = 0
      rw [← hx]
      exact project_tan x _)
  rw [h.variation W hw i j,Data.variation,Data.pairing,Data.pairing,
    h.symmetric _ (dfield W j p)]
  simp only [Data.test,Data.christoffel,dfield,direction] at *
  rw [e.d_symmetric h ht (he j) (he i),e.d_symmetric h (he i) ht (he j),
    e.d_symmetric h (he j) ht (he i)]
  ring

end Change.Isometry

namespace Junction

variable (P : Junction S O G K z) (C : Coordinates B z) (h : Good B z)
  {W : X → Cyl} {Y : V3 → Event}
include P h

theorem covariant {x : Sph} (hw : DifferentiableAt ℝ W (cut z x))
    (ht : ∀ q : Sph, Tan (pt q) (W (cut z q)))
    (hY : DifferentiableAt ℝ Y (pt (B.angle z x)))
    (he : ∀ q : Sph, P.transition.push A W (cut z q) = Y (pt (B.angle z q)))
    {v : V3} (hv : pt x ⬝ᵥ v = 0) {d : Cyl} (hd : Tan (pt x) d) :
    A.pairing W (cut z x) v d =
      K.covariant S.M (labels C O G) Y (pt (B.angle z x)) (C.J x v)
        (P.transition.D (A.atGraph (cut z x)) d) := by
  have hh := C.derivative (P.transition.push_diff (h.1 x) hw) hY he hv
  rw [(P.local_metric x).pairing (h.1 x) hw ht hv hd,P.center C,hh,he x,
    P.pushed C (h.1 x) hv]
  rfl

theorem mean {x : Sph} {a b : V3} (F : Frame a b (pt (B.angle z x)))
    (hw : DifferentiableAt ℝ W (cut z x))
    (ht : ∀ q : Sph, Tan (pt q) (W (cut z q)))
    (hY : DifferentiableAt ℝ Y (pt (B.angle z x)))
    (he : ∀ q : Sph, P.transition.push A W (cut z q) = Y (pt (B.angle z q))) :
    B.radius z (B.angle z x)^2 * A.mean W (cut z x) =
      K.form S.M (labels C O G) Y (pt (B.angle z x)) a a +
      K.form S.M (labels C O G) Y (pt (B.angle z x)) b b := by
  have hp (i j : Fin 3) :
      A.pairing W (cut z x) (dir i (cut z x)) (A.test j (cut z x)) =
        K.form S.M (labels C O G) Y (pt (B.angle z x)) (C.basis x i) (C.basis x j) := by
    have hᵢ : pt x ⬝ᵥ dir i (cut z x) = 0 := project_tan x _
    have hⱼ : pt x ⬝ᵥ dir j (cut z x) = 0 := project_tan x _
    have hd : Tan (pt x) (A.test j (cut z x)) := (dotProduct_comm _ _).trans hⱼ
    rw [P.covariant C h hw ht hY he hᵢ hd,Data.test,P.pushed C (h.1 x) hⱼ]
    rfl
  refine C.trace_symm x F (K.form_left S.M (labels C O G) Y _)
    (K.form_right S.M (labels C O G) Y _) ?_
  intro i j
  rw [(P.local_metric x).second (h.1 x) hw (ht x),hp,hp]

end Junction
end GaussianEnd

end NullPenrose.Uniformization.FG
end
