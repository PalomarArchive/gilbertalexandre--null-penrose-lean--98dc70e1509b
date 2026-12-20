module

public import NullPenrose.Restart.ExtensionOneForm
public import NullPenrose.Restart.ExtensionFocusMetric
public import NullPenrose.Restart.CornerStereoPair

/-!
# Naturality and positivity of the conformal variation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat pullMetric)
open ExtensionMomentum
open GaugeData.Leg

namespace Continuation

open ExtensionFocus (vary)

variable {i j : Bool} {p : Coord} {O : Set ℝ} {G : MetricFamily} {A : PotentialFamily}
  {f : Bool → Coord → ℝ}

lemma scale_decomposition (c : ℝ) (M : Mat) :
    ExtensionFocus.scale 0 1 c M = M + (c - 1) • angularPart M := by
  ext a b
  simp only [ExtensionFocus.scale,angularPart,Matrix.of_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  split <;> ring

theorem vary_pull (hp : p ∈ Stereo.domain i j) (ht : p 1 ∈ O)
    (hg : G i p = pullMetric (Φ i j) (G j) p) (hf : OnOverlap O f) :
    vary (G i) (f i) p = pullMetric (Φ i j) (vary (G j) (f j)) p := by
  change G i p = Rechart.pull (jacMat (Φ i j) p) (G j (Φ i j p)) at hg
  change _ = Rechart.pull (jacMat (Φ i j) p) (vary (G j) (f j) (Φ i j p))
  unfold vary ExtensionFocus.conformal
  rw [scale_decomposition,scale_decomposition,hg,angularPart_pull hp,hf hp ht]
  simp only [Rechart.pull,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]

theorem vary_natural (ho : IsOpen O) (hn : Natural 0 1 O G A) (hf : OnOverlap O f) :
    Natural 0 1 O (fun i => vary (G i) (f i)) A := by
  intro i j p hp h₀ ht
  obtain ⟨hg,ha⟩ := hn i j p hp h₀ ht
  refine ⟨?_,ha⟩
  filter_upwards [hg,(Stereo.domain_open i j).eventually_mem hp,
    (ho.preimage (continuous_apply (1:Index))).eventually_mem ht] with q hq hz hqt
  exact vary_pull hz hqt hq hf

theorem scale_angular_positive {M : Mat} {c : ℝ} (hc : 0 < c) (h : AngularPositive M) :
    AngularPositive (ExtensionFocus.scale 0 1 c M) := by
  intro w h₀ h₁ hw
  have he : RadialChart.pair (ExtensionFocus.scale 0 1 c M) w w =
      c * RadialChart.pair M w w := by
    simp [RadialChart.pair,Matrix.mulVec,dotProduct,Fin.sum_univ_four,h₀,h₁,
      ExtensionFocus.scale,mem_screen]
    ring
  rw [he]
  exact mul_pos hc (h w h₀ h₁ hw)

theorem vary_angular_positive {g : Coord → Mat} (r : Coord → ℝ) (h : AngularPositive (g p)) :
    AngularPositive (vary g r p) :=
  scale_angular_positive (Real.exp_pos _) h

theorem vary_positive {D : Set Plane} (h : ScreenPositive 0 1 O D G)
    (f : Bool → Coord → ℝ) : ScreenPositive 0 1 O D (fun i => vary (G i) (f i)) :=
  fun i p hp => vary_angular_positive (f i) (h i p hp)

lemma adjust_positive {D : Set Plane} (h : ScreenPositive 0 1 O D G)
    (X : Bool → Coord → Coord) (w : Bool → Coord → ℝ) :
    ScreenPositive 0 1 O D (fun i => adjust (G i) (X i) (w i)) := by
  intro i p hp
  simpa only [adjust_value _ _ _ hp.1] using h i p hp

lemma OneForm.zero (O : Set ℝ) : OneForm O 0 := by
  intro i j p _ _ a _
  simp

theorem adjust_twice_natural {X : Bool → Coord → Coord} {w : Bool → Coord → ℝ}
    (ho : IsOpen O) (hn : Natural 0 1 O G A) (hX : OneForm O X) (hw : OnOverlap O w) :
    Natural 0 1 O (fun i => adjust (adjust (G i) (X i) 0) 0 (w i)) A :=
  adjust_natural ho (adjust_natural ho hn hX (w := 0) (by intro i j p _ _; rfl))
    (OneForm.zero O) hw


end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
