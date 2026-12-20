module

public import NullPenrose.Characteristic.ImmersionEnergy

/-!
# Expansion from the ambient metric and the null normal fields
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Immersion

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace Cylinder
variable (S : Cylinder E) (M : Ambient E)

/-- The ambient contraction g(∇_v N,v) on a spacelike level sphere. -/
def shape (N : Base → E) (z : Base) (v : V3) :=
  M.K (S.e z) (S.angular z v) (N z) (S.angular z v) +
    M.g (S.e z) (fderiv ℝ N z (0,v)) (S.angular z v)

/-- Trace sign tested in any ambient orthonormal screen. -/
def Expansion (N : Base → E) (z : Base) (P : ℝ → Prop) :=
  ∀ u v, u ⬝ᵥ z.2 = 0 → v ⬝ᵥ z.2 = 0 → (S.frame z u v).Valid M (S.e z) →
    P (S.shape M N z u + S.shape M N z v)

lemma outgoing {z : Base} (hx : z.2 ∈ S2) {u : V3} (hu : u ⬝ᵥ z.2 = 0) :
    (S.extend.pullback M).K (atH z) (horizontal u) ell (horizontal u) =
      S.shape M S.L z u := by
  rw [S.extend.second_form M hx hu (show ell.2.2 = 0 by rfl)]
  simp only [shape,S.on_sheet,S.screen,S.generator]

lemma ingoing {z : Base} (hx : z.2 ∈ S2) {u : V3} (hu : u ⬝ᵥ z.2 = 0) :
    (S.extend.pullback M).K (atH z) (horizontal u) other (horizontal u) =
      S.shape M S.n z u := by
  rw [S.extend.second_form M hx hu (show other.2.2 = 0 by rfl)]
  simp only [shape,S.on_sheet,S.screen,S.transverse]

end Cylinder

/-- A null segment specified in the ambient spacetime chart. The upper
surface can be a graph over the generators. -/
structure Data (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  M : Ambient E
  S : Cylinder E
  T : V3 → ℝ
  cut : ContDiff ℝ 6 T
  apart : ∀ x ∈ S2, 0 < T x
  null : ∀ z ∈ tube T, S.NullAt M z
  start : ∀ x ∈ S2, S.Expansion M S.n (0,x) (0 ≤ ·)
  finish : ∀ x ∈ S2, S.Expansion M S.L (T x,x) (0 < ·)

namespace Data
variable (D : Data E)

def segment : Affine.Segment where
  M := D.S.extend.pullback D.M
  T := D.T
  smooth := D.S.extend.pullback_C6 D.M
  cut := D.cut
  frame := ⟨D.cut.continuous,D.apart,fun z hz => (D.null z hz).split⟩
  spacelike z hz := (D.null z hz).positive
  expanding x hx := by
    obtain ⟨u,v,ht⟩ := (D.null (D.T x,x) ⟨hx,(D.apart x hx).le,le_rfl⟩).pair
    refine ⟨_,_,ht,?_⟩
    have hu : u ⬝ᵥ x = 0 := ht.hu
    have hv : v ⬝ᵥ x = 0 := ht.hv
    rw [D.S.outgoing D.M hx hu,D.S.outgoing D.M hx hv]
    exact D.finish x hx u v hu hv (Cylinder.NullAt.valid ht)
  trapped x hx := by
    obtain ⟨u,v,ht⟩ := (D.null (0,x) ⟨hx,le_refl _,(D.apart x hx).le⟩).pair
    refine ⟨_,_,ht,?_⟩
    have hu : u ⬝ᵥ x = 0 := ht.hu
    have hv : v ⬝ᵥ x = 0 := ht.hv
    rw [D.S.ingoing D.M hx hu,D.S.ingoing D.M hx hv]
    exact D.start x hx u v hu hv (Cylinder.NullAt.valid ht)

end Data

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
