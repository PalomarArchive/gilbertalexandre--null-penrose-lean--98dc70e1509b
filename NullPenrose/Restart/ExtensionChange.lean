module

public import NullPenrose.Restart.ExtensionMatching
public import NullPenrose.Restart.ExtensionInitial
public import NullPenrose.Restart.GaugeNaturalPhysical

/-!
# Covariance of unconstrained data on a null leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg
open TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
variable {G H J : MetricFamily} {A T W : PotentialFamily}
variable {p : Coord} {i j : Bool}


open ExtensionMomentum (theta cross)

def Same (O : Set ℝ) (a : Bool → Coord → ℝ) :=
  ∀ ⦃i j p⦄, p ∈ Stereo.domain i j → p 0 = 0 → p 1 ∈ O → a i p = a j (Φ i j p)

def remaining (g : Coord → Mat) (a : Coord → Coord) (ν : ℝ) (p : Coord) : Mat :=
  Matrix.of (EinsteinResidual g a ν p)

lemma remaining_eq (g : Coord → Mat) (a : Coord → Coord) (ν : ℝ) (p : Coord) :
    remaining g a ν p = ricci g p + (3*ν) • g p - stress (g p) (exterior a p) := by
  ext
  rfl

namespace Initial
variable (S : Initial ν O D G A)
include S

lemma rechart (h : p ∈ Stereo.domain i j) (hu : p 0 = 0) (ht : p 1 ∈ O) :
    Rechart.Change (Φ i j) (G i) (G j) p :=
  ⟨(Stereo.smooth h).of_le (by simp), S.patch.regular (i := i) ⟨hu,ht,S.window.contains h⟩,
    S.patch.regular (i := j) (S.patch.axes.strip_change h hu ht
      (subset_closure.trans (S.patch.covers j))), (S.natural i j p h hu ht).1⟩

lemma flux_pull (h : p ∈ Stereo.domain i j) (hu : p 0 = 0) (ht : p 1 ∈ O) :
    stress (G i p) (exterior (A i) p) =
      Rechart.pull (jacMat (Φ i j) p) (stress (G j (Φ i j p)) (exterior (A j) (Φ i j p))) := by
  have H := S.rechart h hu ht
  have he := H.form_germ (S.patch.potential i).contDiffAt
    (S.patch.potential j).contDiffAt (S.natural i j p h hu ht).2
  rw [Gauge.stress_energy H.source,Gauge.stress_energy H.target]
  exact H.energy (F' := exterior (A j)) he.self_of_nhds

lemma remaining_pull (h : p ∈ Stereo.domain i j) (hu : p 0 = 0) (ht : p 1 ∈ O) :
    remaining (G i) (A i) ν p = Rechart.pull (jacMat (Φ i j) p)
      (remaining (G j) (A j) ν (Φ i j p)) := by
  have H := S.rechart h hu ht
  rw [remaining_eq,remaining_eq,H.ricci_chart,S.flux_pull h hu ht,H.here]
  simp only [Rechart.pull,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]

lemma theta_same : Same O (fun i => theta (G i)) := by
  intro i j p h hu ht
  have he := S.natural i j p h hu ht
  have hp : OnPlane 0 i j (G i) (G j) (A i) (A j) p := by
    filter_upwards [he.1,he.2] with q h₁ h₂ _
    exact ⟨h₁,h₂⟩
  exact hp.generator_expansion S.patch.axes h hu (S.patch.metric i) (S.patch.metric j)
    (S.patch.block i p ⟨hu,ht,S.window.contains h⟩)
    (S.patch.block j _ (S.patch.axes.strip_change h hu ht (subset_closure.trans (S.patch.covers j))))

lemma current_same : Same O (fun i p => current4 (G i) (exterior (A i)) p 1) := by
  intro i j p h hu ht
  have H := S.rechart h hu ht
  have he := H.form_germ (S.patch.potential i).contDiffAt (S.patch.potential j).contDiffAt
    (S.natural i j p h hu ht).2
  dsimp only
  rw [H.current (Rechart.local_form (S.patch.potential j).contDiffAt) he]
  simp [axes.jac_col h]

end Initial

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
