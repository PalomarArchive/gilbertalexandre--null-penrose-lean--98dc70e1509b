module

public import NullPenrose.Characteristic.ReducedCoefficients

/-!
# Local differentiability of the metric, inverse metric and connection
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

/-- A derivative along one coordinate line, based at `p`. -/
def Directional (p : Coord) (i : Index) (f : Coord → ℝ) (a : ℝ) : Prop :=
  HasDerivAt (fun t => f (update p i t)) a (p i)

namespace Directional

variable {p : Coord} {i : Index} {f g : Coord → ℝ} {a b : ℝ}

lemma pd_eq (h : Directional p i f a) : pd i f p = a := HasDerivAt.deriv h

lemma of_diff (hf : DifferentiableAt ℝ f p) (x : Index) :
    Directional p x f (pd x f p) := by
  have hd : DifferentiableAt ℝ f (update p x (p x)) := by
    simpa only [update_eq_self] using hf
  exact (hd.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_update p x (p x))).differentiableAt.hasDerivAt

lemma of_smooth (hf : ContDiff ℝ ∞ f) (x : Index) :
    Directional p x f (pd x f p) := pd_spec hf p x

lemma first (hf : ContDiffAt ℝ 2 f p) (x : Index) :
    Directional p x f (pd x f p) := of_diff (hf.differentiableAt (by norm_num)) x

lemma second (hf : ContDiffAt ℝ 2 f p) (x y : Index) :
    Directional p x (pd y f) (pd x (pd y f) p) := by
  have hd := (NullPenrose.Curvature.contDiffAt_pd (m := 1) hf (by norm_num) y).differentiableAt
    (by norm_num)
  exact of_diff (hd.congr_of_eventuallyEq (Gauge.pd_local hf y)) x

lemma commute (hf : ContDiffAt ℝ 2 f p) (x y : Index) :
    pd x (pd y f) p = pd y (pd x f) p := by
  rw [Gauge.second_pd hf, Gauge.second_pd hf, NullPenrose.Curvature.pd_comm hf]

lemma add (hf : Directional p i f a) (hg : Directional p i g b) :
    Directional p i (fun z => f z + g z) (a+b) := HasDerivAt.fun_add hf hg

lemma sub (hf : Directional p i f a) (hg : Directional p i g b) :
    Directional p i (fun z => f z - g z) (a-b) := HasDerivAt.fun_sub hf hg

lemma mul (hf : Directional p i f a) (hg : Directional p i g b) :
    Directional p i (fun z => f z * g z) (a * g p + f p * b) := by
  simpa only [Directional, update_eq_self] using HasDerivAt.fun_mul hf hg

lemma div_const (hf : Directional p i f a) (r : ℝ) :
    Directional p i (fun z => f z / r) (a/r) := HasDerivAt.div_const hf r

lemma sum {F : Index → Coord → ℝ} {dF : Index → ℝ}
    (h : ∀ j, Directional p i (F j) (dF j)) :
    Directional p i (fun z => ∑ j, F j z) (∑ j, dF j) :=
  HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)

end Directional

variable {p : Coord} {g : Coord → Mat}

lemma inverse_diff (hg : Gauge.Ctwo g p) (hu : IsUnit (g p)) (x : Index) :
    HasDerivAt (fun t => (g (update p x t))⁻¹)
      (dInv (g p)⁻¹ (pdM g p) x) (p x) := by
  have hd : HasDerivAt (fun t => g (update p x t)) (pdM g p x) (p x) := by
    refine hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k => ?_
    exact Directional.first (hg j k) x
  have hi : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ Mat (Ring.inverse (g p)) (Ring.inverse (g p))))
      (g p) := by
    obtain ⟨u,he⟩ := hu
    rw [← he, Ring.inverse_unit]
    exact hasFDerivAt_ringInverse u
  rw [← update_eq_self x p] at hi
  simp only [dInv, Matrix.nonsing_inv_eq_ringInverse]
  simpa only [update_eq_self, Function.comp_def] using! hi.comp_hasDerivAt _ hd

lemma inverse_pd (hg : Gauge.Ctwo g p) (hu : IsUnit (g p)) (x k l : Index) :
    Directional p x (fun z => (g z)⁻¹ k l) (dInv (g p)⁻¹ (pdM g p) x k l) :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp (inverse_diff hg hu x) k) l

lemma gamma_pd (hg : Gauge.Ctwo g p) (hu : IsUnit (g p)) (x k i j : Index) :
    Directional p x (fun z => christoffel g z k i j)
      ((metricJet g p).gammaDiff x k i j) := by
  have hd (a b c : Index) := Directional.second (hg b c) x a
  exact (Directional.sum (fun l => (inverse_pd hg hu x k l).mul
    (((hd i l j).add (hd j l i)).sub (hd l i j)))).div_const 2

lemma ricci_jet (hg : Gauge.Ctwo g p) (hu : IsUnit (g p)) :
    ricci g p = (metricJet g p).Ricci := by
  ext i j
  have hd (k : Index) := (gamma_pd hg hu k k i j).pd_eq
  have he := (Directional.sum (fun k => gamma_pd hg hu j k k i)).pd_eq
  simp only [ricci, RadialChart.divergence, RadialChart.gradient, RadialChart.contraction, Matrix.add_apply,
    Matrix.sub_apply, Matrix.of_apply, hd, he, MetricJet.Ricci, MetricJet.principal, jet_gamma]

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
