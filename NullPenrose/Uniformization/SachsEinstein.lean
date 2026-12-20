module

public import NullPenrose.Uniformization.SachsRicci

/-!
# The Einstein component and the incoming expansion

The radial derivative of the inward null shape is traced in the
moving frame. Its contraction with the outgoing shape cancels the
corresponding Gauss term. This yields the transverse constraint in
the nonaffine normalization of the luminosity foliation.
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


open AngularFrame (D)

variable (M : Metric)

def nablaW (r : ℝ) (x : Sph) (i l : Idx) :=
  D i (fun y => M.W r y l) x + pt x l * M.W r x i +
    ∑ j, M.Γ r x i j l * M.W r x j

def divW (r : ℝ) (x : Sph) := ∑ i, M.nablaW r x i i

def squareW (r : ℝ) (x : Sph) := ∑ i, M.connection r x i * M.W r x i

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

omit hr in
lemma incoming_trace (t : ℝ) (ht : a < t) (x : Sph) :
    ∑ i, (M.move (some i) .inward t x).2.2 i = M.pressure t x := by
  simp only [h.move_in ht,C_trace]

lemma pressure_differentiable (x : Sph) :
    DifferentiableAt ℝ (fun t => M.pressure t x) r := by
  have he : (fun t => M.pressure t x) =ᶠ[𝓝 r]
      (fun t => ∑ i, (M.move (some i) .inward t x).2.2 i) := by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact (h.incoming_trace t ht x).symm
  exact (DifferentiableAt.fun_sum (u := Finset.univ)
    fun i _ => h.radial_components hr (some i) .inward x i).congr_of_eventuallyEq he

lemma pressure_radial (x : Sph) :
    ∑ i, delta none (fun t y => (M.move (some i) .inward t y).2.2 i) r x =
      _root_.deriv (fun t => M.pressure t x) r :=
  h.trace_radial hr .inward x (fun t ht => h.incoming_trace t ht x)
    (h.pressure_differentiable hr x).hasDerivAt

theorem incoming_curvature (x : Sph) (i l : Idx) :
    (M.R none (some i) .inward r x).2.2 l =
      delta none (fun t y => (M.move (some i) .inward t y).2.2 l) r x -
      M.connection r x i * M.W r x l + (∑ j, M.C r x i j * M.B r x j l) -
      M.nablaW r x i l + M.nonaffinity r x * M.C r x i l := by
  have ht : pt x ⬝ᵥ M.W r x = 0 := h.lift_tangent hr x (M.connection r x)
  have he := tangent_action (M := M) (r := r) ht i l
  simp only [R,bracket,sub_zero,Prod.snd_sub,Pi.sub_apply,nabla,delta,correction,
    h.move_in hr,h.move_en hr,h.move_ee hr,h.move_ie hr,h.move_ij hr,h.move_ei hr,he,nablaW]
  ring

lemma trace_incoming (x : Sph) :
    ∑ i, (M.R none (some i) .inward r x).2.2 i =
      _root_.deriv (fun t => M.pressure t x) r - M.squareW r x +
      (∑ i, ∑ j, M.C r x i j * M.B r x j i) - M.divW r x +
      M.nonaffinity r x * M.pressure r x := by
  simp only [h.incoming_curvature hr,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,h.pressure_radial hr,C_trace,squareW,divW]

/-- The nonaffine equation before introducing the luminosity aspect. -/
theorem einstein_LN (x : Sph) :
    M.einsteinLN r x =
      _root_.deriv (fun t => M.pressure t x) r +
      (2 / r + M.nonaffinity r x) * M.pressure r x +
      gauss (M.slice.atRadius r-sphere) x / r ^ 2 - M.divW r x - M.squareW r x := by
  rw [einsteinLN,h.trace_incoming hr,h.gauss_trace hr]
  ring

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
