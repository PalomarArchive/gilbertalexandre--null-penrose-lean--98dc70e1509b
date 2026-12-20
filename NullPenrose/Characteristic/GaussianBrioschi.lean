module

public import NullPenrose.Characteristic.GaussianPullback

/-!
# Christoffel symbols and the Brioschi formula

All quantities here use ordinary derivatives of coordinate metric
coefficients. At the centre the frame consists of a null pair and two
orthonormal screen vectors. In the two-dimensional Brioschi formula
the contraction uses just the last two basis vectors.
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

abbrev Coefficients := Event → Event → Event → ℝ

namespace Coordinates

variable (g : Coefficients)

def d (a b c : Event) := fderiv ℝ (g b c) 0 a
def dd (a b c e : Event) := fderiv ℝ (fderiv ℝ (g c e)) 0 a b

def lower (a b c : Event) := (d g a b c + d g b a c - d g c a b) / 2

def principal (a b c e : Event) :=
  (dd g a c b e + dd g b e a c - dd g a e b c - dd g b c a e) / 2

def screen (u v a b c e : Event) :=
  lower g a b u * lower g c e u + lower g a b v * lower g c e v

def normals (a b c e : Event) :=
  lower g a b ell * lower g c e other + lower g a b other * lower g c e ell

def R (u v a b c e : Event) :=
  principal g a b c e + (screen g u v a c b e - normals g a c b e) -
    (screen g u v b c a e - normals g b c a e)

/-- Gauss curvature in an orthonormal coordinate basis at the point.
The three coefficient functions are differentiated twice at the origin. -/
def brioschi (u v : Event) :=
  principal g u v v u + screen g u v u v v u - screen g u v v v u u

lemma split (u v : Event) :
    R g u v u v v u =
      brioschi g u v + normals g v v u u - normals g u v v u := by
  unfold R brioschi
  ring

end Coordinates

namespace Raw

variable (M : Raw)

lemma lower_eq {y : Event} (hx : y.2.2 ∈ S2) (a b c : Event) :
    Coordinates.lower (M.pull y) a b c = M.K y a b c := by
  change (M.D y a b c + M.D y b a c - M.D y c a b) / 2 = _
  rw [M.first_coordinate hx, M.first_coordinate hx, M.first_coordinate hx]
  rfl

lemma inverse_pair {y : Event} (hx : y.2.2 ∈ S2) (u v a b c e : Event) :
    Coordinates.screen (M.pull y) u v a b c e - Coordinates.normals (M.pull y) a b c e =
      M.contraction y u v a b c e := by
  simp only [Coordinates.screen, Coordinates.normals, M.lower_eq hx, contraction]
  ring

end Raw

namespace Chart

variable (C : Chart) {z : Base} (hz : z ∈ tube C.S.T)
include hz

lemma pull_second {a b : Event} (ha : Tan z.2 a) (hb : Tan z.2 b) (c e : Event) :
    Coordinates.dd (C.M.pull (atH z)) a b c e =
      C.M.G (atH z) a b c e + inner a c * C.M.Q (atH z) b e +
        inner a e * C.M.Q (atH z) b c +
        inner b c * C.M.Q (atH z) a e +
        inner b e * C.M.Q (atH z) a c := by
  change C.M.D2 (atH z) a b c e = _
  rw [C.M.second_coordinate (y := atH z) hz.1 ha hb, C.angular_metric hz, C.angular_metric hz,
    C.angular_metric hz, C.angular_metric hz]

/-- The full four-index Christoffel formula of the coordinate metric
agrees with the product-background expression. -/
theorem coordinates (u v : Event) {a b c e : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hc : Tan z.2 c) (he : Tan z.2 e) :
    Coordinates.R (C.M.pull (atH z)) u v a b c e = C.M.R (atH z) u v a b c e := by
  rw [Coordinates.R, C.M.inverse_pair (y := atH z) hz.1, C.M.inverse_pair (y := atH z) hz.1,
    C.M.R_formula, Coordinates.principal, C.pull_second hz ha hc, C.pull_second hz hb he,
    C.pull_second hz ha he, C.pull_second hz hb hc]
  simp only [inner_symm b a, inner_symm c b, inner_symm e a, inner_symm e b,
    inner_symm c a, inner_symm e c, C.M.Q_symm _ b a, C.M.Q_symm _ c b, C.M.Q_symm _ e a,
    C.M.Q_symm _ e b, C.M.Q_symm _ c a, C.M.Q_symm _ e c]
  ring

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
