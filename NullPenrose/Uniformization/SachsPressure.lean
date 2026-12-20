module

public import NullPenrose.Uniformization.SachsForms

/-!
# The Bondi–Sachs pressure identity

In the inverse metric trace of the incoming second form the
derivatives of the angular shift give its round divergence. The
variation of the angular volume in the incoming null direction
vanishes. The radial component of that direction gives the remaining
mass coefficient.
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


open Sobolev (roundDiv tangentD)

lemma screen_sum (x : Sph) (k : Idx) :
    ∑ i, sphere k i (pt x) • angular (basis i) = screen x k := by
  ext j
  · simp [screen,angular,Prod.fst_sum]
  · simp [screen,angular,Prod.snd_sum,Prod.fst_sum]
  simp [screen,angular,basis,Pi.single_apply,Prod.snd_sum,Finset.sum_apply,mul_ite,project_apply,
    dotProduct,sphere,eq_comm]

lemma horizontal_sum (f : Field) (r : ℝ) (x : Sph) (k : Idx) :
    ∑ i, sphere k i (pt x) * f.d (point r x) (angular (basis i)) =
      tangentD k (f.restrict.atRadius r) (pt x) := by
  rw [← Field.horizontal,← screen_sum]
  simp only [Field.d,map_sum,map_smul,smul_eq_mul]

variable (M : Metric)

def shiftTerm (r : ℝ) (x : Sph) (i j : Idx) :=
  ∑ l, (M.h j l).val (point r x) * (M.U l).d (point r x) (angular (basis i))

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma co_shift (x : Sph) :
    ∑ i, ∑ j, co M.slice r x i j * M.shiftTerm r x i j = roundDiv (M.profiles.U.atRadius r) x := by
  have he (i : Idx) :
      ∑ j, co M.slice r x i j * M.shiftTerm r x i j =
        ∑ l, sphere l i (pt x) * (M.U l).d (point r x) (angular (basis i)) := by
    have hh (j l : Idx) : (M.h j l).val (point r x) = (M.slice l j).atPoint r x :=
      (h.cut hr x).symmetric j l
    simp only [shiftTerm,Finset.mul_sum,← mul_assoc,hh]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,h.metric.co_metric hr]
  simp only [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => horizontal_sum (M.U k) r x k

lemma co_shift' (x : Sph) :
    ∑ i, ∑ j, co M.slice r x i j * M.shiftTerm r x j i = roundDiv (M.profiles.U.atRadius r) x := by
  rw [Finset.sum_comm, ← h.co_shift hr x]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.metric.co_symm hr]

lemma co_christoffel (x : Sph) :
    ∑ i, ∑ j, co M.slice r x i j *
      M.K (point r x) (angular (basis i)) (angular (basis j)) (M.N (point r x)) =
        -(r ^ 2) * roundDiv (M.profiles.U.atRadius r) x + M.V.val (point r x) := by
  have he (i j : Idx) : co M.slice r x i j *
      M.K (point r x) (angular (basis i)) (angular (basis j)) (M.N (point r x)) =
      -(r ^ 2)/2 * (co M.slice r x i j * M.shiftTerm r x i j +
        co M.slice r x i j * M.shiftTerm r x j i + co M.slice r x i j *
        (M.h i j).d (point r x) (M.N (point r x))) -
      r * (M.N (point r x)).1 * (co M.slice r x i j * (M.slice i j).atPoint r x) := by
    rw [M.K_horizontal (h.cut hr x).radius.ne',shiftTerm,shiftTerm]
    rw [show (M.slice i j).atPoint r x = (M.h i j).val (point r x) from rfl,
      show (point r x).1 = r from rfl]
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    h.co_shift hr,h.co_shift' hr,h.dh_trace hr (h.N_tangent hr x),h.metric.co_trace hr]
  rw [N,show (point r x).1 = r from rfl]
  have hpos := h.start.trans hr
  field_simp
  ring

theorem expansion (x : Sph) :
    M.profiles.Q.atPoint r x * M.pressure r x =
      roundDiv (M.profiles.U.atRadius r) x - M.profiles.V.atPoint r x / r ^ 2 := by
  rw [h.pressure_K hr,h.co_christoffel hr]
  have hpos := h.start.trans hr
  rw [show M.profiles.V.atPoint r x = M.V.val (point r x) from rfl]
  field_simp
  ring

end Regular

/-- Equality of the fields of the induced null geometry, tested
only on the sheet in the exterior. -/
structure Induces (X : Fields) (a : ℝ) : Prop where
  regular : M.Regular a
  metric : ∀ r > a, ∀ x i j, (X.g i j).atPoint r x = (M.slice i j).atPoint r x
  connection : ∀ r > a, ∀ x i, (X.w i).atPoint r x = M.connection r x i
  acceleration : ∀ r > a, ∀ x, X.kappa r (pt x) = M.nonaffinity r x
  pressure : ∀ r > a, ∀ x, X.pressure.atPoint r x = M.pressure r x

namespace Induces

variable {M : Metric} {X : Fields} {a : ℝ} {p : Ex} (h : M.Induces X a)
include h

theorem coordinates : M.profiles.Coordinates X a where
  tangent := fun _ hr x => (h.regular.cut hr x).tangent
  lapse := fun r hr x => by
    rw [h.acceleration r hr]
    exact h.regular.lapse hr x
  shift := fun r hr x i => by
    simp only [h.metric r hr,h.connection r hr]
    exact h.regular.shift hr x i
  expansion := fun r hr x => by
    rw [h.pressure r hr]
    exact h.regular.expansion hr x

theorem identification (hn : M.profiles.Normalized) (s : X.Solves p a) {P : ℝ × Fit.E3}
    (hP : Tendsto X.normalized atTop (𝓝 P)) : Tendsto M.profiles.moments atTop (𝓝 P) :=
  h.coordinates.identification hn s hP

theorem mass_aspect (hn : M.profiles.Normalized) (s : X.Solves p a) {P : ℝ × Fit.E3}
    (hP : Tendsto X.normalized atTop (𝓝 P)) {m : Sph → ℝ} (hm : Integrable m skyMeasure)
    (hl : Tendsto (fun r => ∫ x, ‖M.profiles.mass r x - m x‖ ∂skyMeasure) atTop (𝓝 0)) :
    Avg m P.1 ∧ Avg (fun x => m x • (x:Fit.E3)) P.2 :=
  h.coordinates.mass_aspect hn s hP hm hl

end Induces

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
