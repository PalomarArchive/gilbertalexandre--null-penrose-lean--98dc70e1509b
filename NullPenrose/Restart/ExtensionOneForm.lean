module

public import NullPenrose.Restart.ExtensionWindow
public import NullPenrose.Restart.ExtensionMomentum

/-!
# Angular one-forms and the naturality of the transverse corrections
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

/-- Only the two angular components enter the mixed correction. -/
def OneForm (O : Set ℝ) (X : Bool → Coord → Coord) :=
  ∀ ⦃i j p⦄, p ∈ Stereo.domain i j → p 1 ∈ O → ∀ a ∈ screen 0 1,
    X i p a = ∑ b ∈ screen 0 1, jacMat (Φ i j) p b a * X j (Φ i j p) b

variable {i j : Bool} {p : Coord} {O : Set ℝ} {G : MetricFamily} {A : PotentialFamily}
  {X : Bool → Coord → Coord} {w : Bool → Coord → ℝ}

lemma jac_screen (hp : p ∈ Stereo.domain i j) {a k : Index}
    (hne : jacMat (Φ i j) p k a ≠ 0) : k ∈ screen 0 1 ↔ a ∈ screen 0 1 := by
  have hf {u v : Index} (hx : Axes u v) : k = u ↔ a = u := by
    constructor
    · intro hk
      by_contra ha
      exact hne (by rw [hk,hx.jac_row,ite_eq_right ha])
    intro ha
    by_contra hk
    exact hne (by rw [ha,hx.jac_col hp,ite_eq_right hk])
  simp only [mem_screen,Ne,hf axes.flip,hf axes]

def angularPart (M : Mat) : Mat :=
  Matrix.of fun a b => if a ∈ screen 0 1 ∧ b ∈ screen 0 1 then M a b else 0

theorem angularPart_pull (hp : p ∈ Stereo.domain i j) (M : Mat) :
    angularPart (Rechart.pull (jacMat (Φ i j) p) M) =
    Rechart.pull (jacMat (Φ i j) p) (angularPart M) := by
  ext a b
  simp only [angularPart,Matrix.of_apply,Rechart.pull_apply]
  by_cases h : a ∈ screen 0 1 ∧ b ∈ screen 0 1
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hk : jacMat (Φ i j) p k a = 0
    · simp [hk]
    by_cases hl : jacMat (Φ i j) p l b = 0
    · simp [hl]
    rw [ite_eq_left ⟨(jac_screen hp hk).mpr h.1,(jac_screen hp hl).mpr h.2⟩]
  rw [ite_eq_right h]
  symm
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  by_cases hk : jacMat (Φ i j) p k a = 0
  · simp [hk]
  by_cases hl : jacMat (Φ i j) p l b = 0
  · simp [hl]
  simp [jac_screen hp hk,jac_screen hp hl,h]

def mixedPart (Y : Coord) : Mat :=
  Matrix.of fun a b => if a = 1 then if b ∈ screen 0 1 then Y b else 0 else 0

lemma OneForm.project (hX : OneForm O X) (hp : p ∈ Stereo.domain i j) (ht : p 1 ∈ O)
    (b : Index) :
    (if b ∈ screen 0 1 then X i p b else 0) =
      ∑ k, jacMat (Φ i j) p k b * (if k ∈ screen 0 1 then X j (Φ i j p) k else 0) := by
  by_cases hb : b ∈ screen 0 1
  · rw [ite_eq_left hb,hX hp ht b hb]
    simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [ite_eq_right hb]
  symm
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : jacMat (Φ i j) p k b = 0
  · simp [hk]
  simp [jac_screen hp hk,hb]

lemma OneForm.mixedPart_pull (hX : OneForm O X) (hp : p ∈ Stereo.domain i j) (ht : p 1 ∈ O) :
    mixedPart (X i p) = Rechart.pull (jacMat (Φ i j) p) (mixedPart (X j (Φ i j p))) := by
  ext a b
  simp only [mixedPart,Matrix.of_apply,Rechart.pull_apply,mul_ite,mul_zero,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,axes.jac_row]
  by_cases ha : a = 1 <;> simp [ha,hX.project hp ht,mul_ite]

lemma adjust_decomposition (g : Coord → Mat) (Y : Coord → Coord) (r : Coord → ℝ) (q : Coord) :
    adjust g Y r q = g q +
      q 0 • (mixedPart (Y q) + (mixedPart (Y q))ᵀ + r q • angularPart (g q)) := by
  ext a b
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
    simp [ha,hb,adjust,correction,mixedPart,angularPart,mem_screen]

theorem adjust_pull (hp : p ∈ Stereo.domain i j) (ht : p 1 ∈ O)
    (hg : G i p = pullMetric (Φ i j) (G j) p) (hX : OneForm O X) (hw : OnOverlap O w) :
    adjust (G i) (X i) (w i) p =
      pullMetric (Φ i j) (adjust (G j) (X j) (w j)) p := by
  change G i p = Rechart.pull (jacMat (Φ i j) p) (G j (Φ i j p)) at hg
  change _ = Rechart.pull (jacMat (Φ i j) p) (adjust (G j) (X j) (w j) (Φ i j p))
  rw [adjust_decomposition,adjust_decomposition,hg,hX.mixedPart_pull hp ht,
    angularPart_pull hp,hw hp ht,axes.flip.param]
  simp only [Rechart.pull,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

theorem adjust_natural (ho : IsOpen O) (hn : Natural 0 1 O G A)
    (hX : OneForm O X) (hw : OnOverlap O w) :
    Natural 0 1 O (fun i => adjust (G i) (X i) (w i)) A := by
  intro i j p hp h₀ ht
  obtain ⟨hg,ha⟩ := hn i j p hp h₀ ht
  refine ⟨?_,ha⟩
  filter_upwards [hg,(Stereo.domain_open i j).eventually_mem hp,
    (ho.preimage (continuous_apply (1:Index))).eventually_mem ht] with q hq hz hqt
  exact adjust_pull hz hqt hq hX hw


end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
