module

public import NullPenrose.Uniformization.FGGaussianAtlas

/-!
# Gluing Gaussian and Fefferman–Graham coordinates

The common null sheet and its orientation are expressed in the two
coordinate systems. The transition is an isometry on an open neighborhood
of each last cut. No optical derivatives appear in these hypotheses.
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


namespace Source

variable (S : Source)

/-- Initial trappedness and the contracted dominant condition for the
Einstein tensor of the actual metric on the whole null hypersurface. -/
structure Hypotheses (ν : ℝ) : Prop where
  trapped : InitiallyTrapped S.M
  dominant : ∀ z : Base, z.2 ∈ S2 → 0 ≤ z.1 →
    ∃ u v : Event, (Tetrad.standard u v).Valid S.M (atH z) ∧
      ∀ a : Event, Tan z.2 a → 0 ≤ a.1 → 0 ≤ a.2.1 → S.M.g (atH z) a a ≤ 0 →
        0 ≤ S.M.einstein ν (atH z) u v ell a

/-- A cut is just the time along each original generator. -/
structure Cut where
  T : V3 → ℝ
  smooth : ContDiff ℝ 6 T
  positive : ∀ x ∈ S2, 0 < T x

def Cut.event (K : Cut) (x : V3) := atH (K.T x,x)

variable {S} {ν : ℝ} (h : S.Hypotheses ν) (K : Cut)

def segment (h : S.Hypotheses ν) (K : Cut) (he : FinallyExpanding S.M K.T) : Segment where
  M := S.M
  T := K.T
  smooth := S.smooth
  cut := K.smooth
  frame := ⟨K.smooth.continuous,K.positive,fun z hz => S.split z hz.1 hz.2.1⟩
  spacelike z hz := S.spacelike z hz.1 hz.2.1
  expanding := he
  trapped := h.trapped

lemma energy (he : FinallyExpanding S.M K.T) :
    (segment h K he).geometry.EnergyCondition ν := by
  intro z hz
  obtain ⟨u,v,hu,hv⟩ := h.dominant z hz.1 hz.2.1
  exact ⟨u,v,hu,fun a ha => hv a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2⟩

end Source

structure Change where
  f : Cyl → Event
  regular : ContDiff ℝ 2 f

namespace Change

def D (P : Change) (c : Cyl) := fderiv ℝ P.f c
def H (P : Change) (c : Cyl) := fderiv ℝ P.D c

/-- A local isometry of the four-dimensional manifolds. No conditions are
placed on normal derivatives in the auxiliary radial direction of the
ambient three-component angular representation. -/
def Isometry (P : Change) (A : Data) (M : Raw) (c : Cyl) : Prop :=
  ∀ᶠ y in 𝓝 c, y.2.2 ∈ S2 →
    (P.f y).2.2 ∈ S2 ∧ ∀ u v : Cyl, Tan y.2.2 u → Tan y.2.2 v →
      A.physical y u v = M.g (P.f y) (P.D y u) (P.D y v)

lemma D_C1 (P : Change) : ContDiff ℝ 1 P.D := P.regular.fderiv_right (by norm_num)
lemma diff (P : Change) (c : Cyl) : DifferentiableAt ℝ P.f c :=
  P.regular.differentiable (by norm_num) c

end Change

open SmoothSky
variable {A : Data} {B : A.Atlas} {z : ℝ}

def endLabel (O : Observer) (G : A.GeneratorFlow 5) (z : ℝ) (u : V3) :=
  boost O (G.toWall (z,u))

lemma endLabel_angle (C : Coordinates B z) (O : Observer) (G : A.GeneratorFlow 5)
    (x : Sph) :
    labels C O G (pt (B.angle z x)) = endLabel O G z (pt x) := by
  rw [labels,C.inv,Homeomorph.symm_apply_apply]
  rfl

/-- The two coordinate charts meet along a null sheet. The metric
agrees on an open neighborhood of the terminal sphere. The incoming
normal, normal connection, expansions and mass aspect are not part
of the gluing data. -/
structure Junction (S : Source) (O : Observer) (G : A.GeneratorFlow 5)
    (K : Source.Cut) (z : ℝ) where
  transition : Change
  local_metric : ∀ x : Sph,
    transition.Isometry A S.M (A.atGraph (cut z x))
  on_cut : ∀ x : Sph,
    transition.f (A.atGraph (cut z x)) = K.event (endLabel O G z (pt x))
  on_sheet : ∀ x : Sph, ∀ᶠ p in 𝓝 (cut z x), p.2 ∈ S2 →
    (transition.f (A.atGraph p)).2.1 = 0
  outward : ∀ x : Sph, 0 < (transition.D (A.atGraph (cut z x)) (A.ell (cut z x))).1

end GaussianEnd

end NullPenrose.Uniformization.FG
end
