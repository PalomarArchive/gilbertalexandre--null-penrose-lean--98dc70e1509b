module

public import NullPenrose.Uniformization.SachsCurvature

/-!
# Null Raychaudhuri equation in luminosity gauge

Trace the curvature of the spacetime connection on the outgoing
generator. The derivative of the expansion cancels the isotropic
part of the squared shape, leaving the angular shear and nonaffinity.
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

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma trace_radial (B : Label) (x : Sph) {f : ℝ → ℝ} {df : ℝ}
    (he : ∀ t > a, ∑ i, (M.move (some i) B t x).2.2 i = f t)
    (hd : HasDerivAt f df r) :
    ∑ i, delta none (fun t y => (M.move (some i) B t y).2.2 i) r x = df := by
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (h.radial_components hr (some i) B x i).hasDerivAt).unique
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht
  exact he t ht

lemma expansion_radial (x : Sph) :
    ∑ i, delta none (fun t y => (M.move (some i) .out t y).2.2 i) r x = -2 / r ^ 2 := by
  apply h.trace_radial hr .out x (f := fun t => 2 / t)
  · intro t ht
    simp only [h.move_ie ht]
    exact h.B_trace ht x
  simpa using! (hasDerivAt_const r (2:ℝ)).div (hasDerivAt_id' r) (h.start.trans hr).ne'

lemma outgoing_curvature (x : Sph) (i l : Idx) :
    (M.R (some i) none .out r x).2.2 l =
      M.nonaffinity r x * M.B r x i l -
      (delta none (fun t y => (M.move (some i) .out t y).2.2 l) r x +
        ∑ j, M.B r x i j * M.B r x j l) := by
  have hd : delta (some i) (fun t y => (M.move none .out t y).2.2 l) r x = 0 := by
    simp only [delta,h.move_ee hr,Pi.zero_apply,AngularFrame.D_const]
  simp only [R,bracket,sub_zero,nabla,Prod.snd_sub,Pi.sub_apply,h.move_ee hr,
    h.move_ie hr,h.move_ei hr,correction,hd,Pi.zero_apply,zero_mul,mul_zero,zero_add,
    add_zero,Finset.sum_const_zero]

theorem ricci_LL (x : Sph) :
    M.ricciLL r x = 2 / r * M.nonaffinity r x -
      traceSq (M.slice.atRadius r) (M.slice.dot.atRadius r) (pt x) := by
  simp only [ricciLL,h.outgoing_curvature hr,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,h.B_trace hr,h.expansion_radial hr,h.B_square hr]
  ring

theorem nonaffinity_eq (x : Sph) :
    M.nonaffinity r x = (r/2) * (traceSq (M.slice.atRadius r)
      (M.slice.dot.atRadius r) (pt x) + M.ricciLL r x) := by
  rw [h.ricci_LL hr]
  have hr' := h.start.trans hr
  field_simp
  ring

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
