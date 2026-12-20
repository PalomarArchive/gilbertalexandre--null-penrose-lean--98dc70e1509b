module

public import NullPenrose.Restart.ReducedEquations
public import NullPenrose.Restart.CoordinateBianchi

/-!
# Partial derivatives of the reduced equations in the radial coordinates
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart (Index Mat)
open Matrix Set Filter Topology Function Finset
open NullPenrose.Curvature
namespace Gauge
open scoped ContDiff


variable {g F : Coord → Mat} {p : Coord}

abbrev inv (g : Coord → Mat) (p : Coord) := (g p)⁻¹

abbrev Γ (g : Coord → Mat) (k i j : Index) := christoffel g (inv g) k i j

abbrev Regular (g : Coord → Mat) (p : Coord) := MetricC3 g (inv g) p

abbrev Ctwo (F : Coord → Mat) (p : Coord) :=
  ∀ i j, ContDiffAt ℝ 2 (fun z => F z i j) p

lemma pd_identify {f : Coord → ℝ} (hf : DifferentiableAt ℝ f p) (i : Index) :
    RadialChart.pd i f p = pd i f p := by
  have h : HasFDerivAt f (fderiv ℝ f p) (update p i (p i)) := by
    simpa only [update_eq_self] using hf.hasFDerivAt
  exact (h.comp_hasDerivAt _ (hasDerivAt_update p i (p i))).deriv

lemma pd_local {f : Coord → ℝ} (hf : ContDiffAt ℝ 2 f p) (i : Index) :
    RadialChart.pd i f =ᶠ[𝓝 p] pd i f :=
  (hf.eventually (by simp)).mono (fun _ h => pd_identify (h.differentiableAt (by norm_num)) i)

lemma second_pd {f : Coord → ℝ} (hf : ContDiffAt ℝ 2 f p) (i j : Index) :
    RadialChart.pd i (RadialChart.pd j f) p = pd i (pd j f) p := by
  have hd := (contDiffAt_pd (m := 1) hf (by norm_num) j).differentiableAt (by norm_num)
  rw [pd_identify (hd.congr_of_eventuallyEq (pd_local hf j)),pd_congr (pd_local hf j)]

lemma gamma_eq (h : Regular g p) (k i j : Index) :
    RadialChart.christoffel g p k i j = Γ g k i j p := by
  rw [Γ,christoffel_eq]
  simp only [RadialChart.christoffel,Matrix.of_apply,inv,pd_identify (h.metricNear.diff _ _)]
  ring

lemma gamma_local (h : Regular g p) (k i j : Index) :
    (fun z => RadialChart.christoffel g z k i j) =ᶠ[𝓝 p] Γ g k i j :=
  h.eventually.mono fun _ h' => gamma_eq h' k i j

lemma gamma_diff (h : Regular g p) (k i j : Index) :
    DifferentiableAt ℝ (fun z => RadialChart.christoffel g z k i j) p :=
  (h.diff_christoffel _ _ _).congr_of_eventuallyEq (gamma_local h _ _ _)

lemma gamma_pd (h : Regular g p) (a k i j : Index) :
    RadialChart.pd a (fun z => RadialChart.christoffel g z k i j) p = pd a (Γ g k i j) p := by
  rw [pd_identify (gamma_diff h k i j),pd_congr (gamma_local h k i j)]

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
