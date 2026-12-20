module

public import NullPenrose.Uniformization.SachsProjection

/-!
# Lower components in the moving null frame

The generator and projected coordinate fields commute. The null pair
has constant inner products and is orthogonal to the angular fields.
Metric compatibility therefore determines every component involving
a derivative of the inward null normal.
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


def outgoing (M : Metric) (r : ℝ) (x : Sph) (i j : Idx) :=
  r * (M.slice i j).atPoint r x + r ^ 2 / 2 * (M.slice.dot i j).atPoint r x

lemma Valid.frame_out {M : Metric} {z : Event} (h : M.Valid z) (A : Label) :
    M.g z (M.frame .out z) (M.frame A z) =
      match A with | .inward => -1 | _ => 0 := by
  cases A with
  | out => exact h.null.1
  | inward => exact h.null.2.2.1
  | axis i => exact (h.null.2.2.2 _).2

lemma Valid.frame_inward {M : Metric} {z : Event} (h : M.Valid z) (A : Label) :
    M.g z (M.frame .inward z) (M.frame A z) =
      match A with | .out => -1 | _ => 0 := by
  cases A with
  | out => exact (h.symm _ _).trans h.null.2.2.1
  | inward => exact h.null.2.1
  | axis i => exact (h.null.2.2.2 _).1

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma frame_tangent (x : Sph) (A : Label) :
    tangent (point r x) (M.frame A (point r x)) := by
  cases A with
  | out => exact ell_tangent _ _
  | inward => exact h.n_tangent hr x
  | axis i => exact screen_tangent _ _ i

lemma lowered_out_swap {x : Sph} {v : Event} (hv : tangent (point r x) v) (A : Label) :
    M.lowered (point r x) v A .out = -M.lowered (point r x) v .out A :=
  eq_neg_of_add_eq_zero_right (h.lowerD_const hr hv (frame_diff (h.cut hr x) .out)
    (frame_diff (h.cut hr x) A) (fun _ hz => hz.frame_out A))

lemma lowered_in_swap {x : Sph} {v : Event} (hv : tangent (point r x) v) (A : Label) :
    M.lowered (point r x) v .inward A = -M.lowered (point r x) v A .inward :=
  eq_neg_of_add_eq_zero_left (h.lowerD_const hr hv (frame_diff (h.cut hr x) .inward)
    (frame_diff (h.cut hr x) A) (fun _ hz => hz.frame_inward A))

lemma lowered_oo {x : Sph} {v : Event} (hv : tangent (point r x) v) :
    M.lowered (point r x) v .out .out = 0 := by
  linarith only [h.lowered_out_swap hr hv .out]

lemma lowered_nn {x : Sph} {v : Event} (hv : tangent (point r x) v) :
    M.lowered (point r x) v .inward .inward = 0 := by
  linarith only [h.lowered_in_swap hr hv .inward]

lemma lowered_torsion (x : Sph) (i : Idx) (A : Label) :
    M.lowered (point r x) ell (.axis i) A = M.lowered (point r x) (screen x i) .out A := by
  rw [lowered_axis (h.cut hr x),M.lowered_out,M.frame_screen,
    h.K_symm hr _ (h.frame_tangent hr x A)]
  have he : angular ell.2.2 = 0 := rfl
  have hz : M.g (point r x) 0 (M.frame A (point r x)) = 0 := by
    simpa using M.g_smul (point r x) 0 (M.frame A (point r x)) 0
  rw [he,hz,mul_zero,sub_zero]

lemma lowered_acceleration (x : Sph) (j : Idx) :
    M.lowered (point r x) ell .out (.axis j) = 0 := by
  rw [lowered_out,M.K_ellell (h.cut hr x).radius.ne',M.frame_screen,
    show (screen x j).2.1 = 0 from rfl,mul_zero]

lemma lowered_outgoing (x : Sph) (i j : Idx) :
    M.lowered (point r x) (screen x i) .out (.axis j) = M.outgoing r x i j := by
  rw [lowered_out,M.frame_screen]
  exact h.K_out hr x i j

lemma lowered_incoming (x : Sph) (i j : Idx) :
    M.lowered (point r x) (screen x i) (.axis j) .inward = -M.second r x i j := by
  rw [lowered_axis (h.cut hr x),M.frame_screen,second,neg_neg]
  have he : M.g (point r x) (angular (screen x i).2.2) (M.frame .inward (point r x)) = 0 :=
    ((h.cut hr x).symm _ _).trans ((h.cut hr x).null.2.2.2 _).1
  rw [he,mul_zero,sub_zero]
  rfl

lemma lowered_angular (x : Sph) (i j k : Idx) :
    M.lowered (point r x) (screen x i) (.axis j) (.axis k) =
      r ^ 2 * Ambient.lower (M.slice.atRadius r-sphere) k i j (pt x) -
        pt x j * (r ^ 2 * (M.slice i k).atPoint r x) := by
  rw [lowered_axis (h.cut hr x),M.frame_screen,M.frame_screen,h.K_screen hr]
  rw [show angular (screen x i).2.2 = screen x i from rfl,h.g_screen hr]
  rfl

end Regular

lemma lowered_kappa (M : Metric) (r : ℝ) (x : Sph) :
    M.lowered (point r x) ell .out .inward = -M.nonaffinity r x := by
  rw [lowered_out,nonaffinity,neg_neg]
  rfl

lemma lowered_w (M : Metric) (r : ℝ) (x : Sph) (i : Idx) :
    M.lowered (point r x) (screen x i) .out .inward = -M.connection r x i := by
  rw [lowered_out,connection,neg_neg]
  rfl

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
