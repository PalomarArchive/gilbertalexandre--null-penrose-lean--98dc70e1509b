module

public import NullPenrose.Uniformization.SachsSmooth

/-!
# Curvature of the spacetime connection along the sheet

The direction arguments are tangent to the sheet. The transported
vector can also be the inward normal. We take the commutator of two
actual covariant derivatives and subtract the angular frame bracket.
The outgoing row of the Einstein tensor only uses these restrictions
of spacetime curvature.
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


namespace Sachs


namespace Metric


open AngularFrame (D Smooth)

variable (M : Metric)

def delta (A : Dir) (f : ℝ → Sph → ℝ) (r : ℝ) (x : Sph) : ℝ :=
  match A with
  | none => _root_.deriv (fun t => f t x) r
  | some i => D i (f r) x

def correction (A : Dir) (x : Sph) (v : V3) (l : Idx) : ℝ :=
  match A with
  | none => 0
  | some i => pt x l * v i

/-- Product rule in the null frame. The last three entries are
the coefficients of a tangent vector in the embedded sky. -/
def nabla (A : Dir) (F : ℝ → Sph → Event) (r : ℝ) (x : Sph) : Event :=
  let v := F r x
  let L := M.move A .out r x
  let N := M.move A .inward r x
  let T := fun i => M.move A (.axis i) r x
  (delta A (fun t y => (F t y).1) r x +
      v.1 * L.1 + v.2.1 * N.1 + ∑ i, v.2.2 i * (T i).1,
   delta A (fun t y => (F t y).2.1) r x +
      v.1 * L.2.1 + v.2.1 * N.2.1 + ∑ i, v.2.2 i * (T i).2.1,
   fun l => delta A (fun t y => (F t y).2.2 l) r x + correction A x v.2.2 l +
      v.1 * L.2.2 l + v.2.1 * N.2.2 l + ∑ i, v.2.2 i * (T i).2.2 l)

def bracket (A B : Dir) (C : Label) (r : ℝ) (x : Sph) : Event :=
  match A, B with
  | some i, some j =>
    pt x i • M.move (some j) C r x - pt x j • M.move (some i) C r x
  | _, _ => 0

def R (A B : Dir) (C : Label) (r : ℝ) (x : Sph) : Event :=
  M.nabla A (M.move B C) r x - M.nabla B (M.move A C) r x - M.bracket A B C r x

/-- Null trace of the Riemann tensor. -/
def ricciLL (r : ℝ) (x : Sph) :=
  ∑ i, (M.R (some i) none .out r x).2.2 i

/-- Mixed null trace. The generator coefficient incorporates the
minus sign in the inverse metric of the null pair. -/
def ricciLA (r : ℝ) (x : Sph) (i : Idx) :=
  (∑ j, (M.R (some j) (some i) .out r x).2.2 j) + (M.R none (some i) .out r x).1

def screenRic (r : ℝ) (x : Sph) (j k : Idx) :=
  ∑ i, (M.R (some i) (some j) (.axis k) r x).2.2 i

/-- The Einstein component on the null pair equals half the screen
trace of the spacetime Ricci tensor. -/
def einsteinLN (r : ℝ) (x : Sph) :=
  (∑ i, (M.R none (some i) .inward r x).2.2 i) +
    (∑ j, ∑ k, M.qInv r x j k * M.screenRic r x j k) / 2

lemma R_skew (A B : Dir) (C : Label) (r : ℝ) (x : Sph) :
    M.R A B C r x = -M.R B A C r x := by
  cases A <;> cases B <;> simp only [R,bracket] <;> abel

/-- Correction to componentwise differentiation obtained by
differentiating the radial kernel condition. -/
lemma project_D {V : Sph → V3} (hv : Smooth 1 V) (ht : ∀ y, pt y ⬝ᵥ V y = 0)
    (i : Idx) (x : Sph) (l : Idx) :
    project (pt x) (D i V x) l =
      D i (fun y => V y l) x + correction (some i) x (V x) l := by
  have he : (fun y => pt y ⬝ᵥ V y) = fun _ => 0 := funext ht
  have hd := AngularFrame.D_dot i x (AngularFrame.smooth_pt 1) hv
  rw [he,AngularFrame.D_const,AngularFrame.D_pt,project_symm,project_eq (ht x),
    Sobolev.ContinuousGradient.coordinate_dot] at hd
  have hn := eq_neg_of_add_eq_zero_right hd.symm
  rw [project_apply,hn,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,AngularFrame.D_component _ _ _ hv,
    correction]
  ring

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

theorem move_tangent (A : Dir) (B : Label) (x : Sph) :
    pt x ⬝ᵥ (M.move A B r x).2.2 = 0 :=
  h.lift_tangent hr x (fun i => M.lowered (point r x) (dir x A) B (.axis i))

lemma move_spatial (A : Dir) (B : Label) :
    Smooth 1 (fun x => (M.move A B r x).2.2) :=
  (h.move_angular hr A B).comp (F := fun y : Event => y.2.2) (by fun_prop)

lemma projected_move (A : Dir) (B : Label) (i : Idx) (x : Sph) (l : Idx) :
    project (pt x) (D i (fun y => (M.move A B r y).2.2) x) l =
      delta (some i) (fun t y => (M.move A B t y).2.2 l) r x +
        correction (some i) x (M.move A B r x).2.2 l :=
  project_D (h.move_spatial hr A B) (h.move_tangent hr A B) i x l

lemma radial_components (A : Dir) (B : Label) (x : Sph) (l : Idx) :
    DifferentiableAt ℝ (fun t => (M.move A B t x).2.2 l) r :=
  ((coord l).differentiable _).comp r ((h.move_radial hr A B x).differentiableAt
    (by simp)).snd.snd

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
