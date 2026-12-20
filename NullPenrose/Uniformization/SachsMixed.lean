module

public import NullPenrose.Uniformization.SachsShape

/-!
# Mixed Ricci component

Taking the trace of the angular Codazzi identity contributes
the shear divergence. The remaining term in which the shape acts
on the connection cancels exactly against the transverse part of
the null trace.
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

omit h hr in
lemma tangent_action {x : Sph} {v : V3} (hv : pt x ⬝ᵥ v = 0) (i l : Idx) :
    ∑ k, v k * M.L r x i k l = ∑ k, M.Γ r x i k l * v k := by
  have he (k : Idx) :
      v k * M.L r x i k l = M.Γ r x i k l * v k -
        (pt x k * v k) * project (pt x) (basis i) l := by
    rw [L,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.sum_mul,show ∑ k, pt x k * v k = 0 from hv,
    zero_mul,sub_zero]

lemma double_out (x : Sph) (i j l : Idx) :
    (M.nabla (some i) (M.move (some j) .out) r x).2.2 l =
      M.DB r x i j l - pt x j * M.B r x i l +
        (∑ k, M.Γ r x i j k * M.B r x k l) +
        M.connection r x j * M.B r x i l := by
  have he := tangent_action (M := M) (r := r) (v := M.B r x j) (x := x) (h.B_tangent hr x j) i l
  simp only [nabla,h.move_ie hr,h.move_in hr,h.move_ij hr,delta,correction,zero_mul,
    add_zero,he,DB,Finset.sum_sub_distrib]
  ring

theorem codazzi (x : Sph) (i j l : Idx) :
    (M.R (some i) (some j) .out r x).2.2 l =
      M.DB r x i j l - M.DB r x j i l +
        M.connection r x j * M.B r x i l - M.connection r x i * M.B r x j l := by
  simp only [R,bracket,Prod.snd_sub,Prod.smul_snd,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    h.double_out hr,h.move_ie hr,h.Γ_symm hr x j i]
  ring

lemma trace_codazzi (x : Sph) (i : Idx) :
    ∑ j, (M.R (some j) (some i) .out r x).2.2 j =
      shearDiv (M.slice.atRadius r) (M.slice.dot.atRadius r) i (pt x) +
        M.connection r x i * (2 / r) - ∑ j, M.connection r x j * M.B r x i j := by
  simp only [h.codazzi hr,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    h.DB_divergence hr,h.DB_trace hr,← Finset.mul_sum,h.B_trace hr,sub_zero]

lemma mixed_generator (x : Sph) (i : Idx) :
    (M.R none (some i) .out r x).1 =
      _root_.deriv (fun t => M.connection t x i) r - D i (M.nonaffinity r) x +
        ∑ j, M.connection r x j * M.B r x i j := by
  have hd : delta none (fun t y => (M.move (some i) .out t y).1) r x =
      _root_.deriv (fun t => M.connection t x i) r := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [lt_mem_nhds hr] with t ht
    exact congrArg Prod.fst (h.move_ie ht x i)
  rw [R,show M.bracket none (some i) .out r x = 0 from rfl,sub_zero,Prod.fst_sub,nabla,nabla]
  simp only [delta] at hd
  simp only [hd,delta,h.move_ie hr,h.move_ee hr,h.move_ij hr,h.move_ei hr,h.move_in hr,
    h.move_en hr,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,
    mul_comm (M.B r x i _)]
  ring

/-- The angular connection equation before multiplying by r². -/
theorem ricci_LA (x : Sph) (i : Idx) :
    M.ricciLA r x i = _root_.deriv (fun t => M.connection t x i) r +
      (2 / r) * M.connection r x i +
      shearDiv (M.slice.atRadius r) (M.slice.dot.atRadius r) i (pt x) -
        D i (M.nonaffinity r) x := by
  rw [ricciLA,h.trace_codazzi hr,h.mixed_generator hr]
  ring

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
