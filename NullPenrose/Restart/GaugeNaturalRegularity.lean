module

public import NullPenrose.Restart.GaugeNaturalEquations
public import NullPenrose.Characteristic.ReducedSystem

/-!
# Regularity of the two gauge errors for local fields
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart (Index Mat)
open Matrix Set Filter Topology Function Finset
open NullPenrose.Curvature
open Gauge
namespace Rechart
open scoped ContDiff


variable {g g' F F' : Coord → Mat} {p : Coord} {Φ a a' : Coord → Coord}


open scoped Matrix.Norms.Operator

lemma local_pd {f : Coord → ℝ} (hf : ContDiffAt ℝ ∞ f p) (i : Index) :
    ContDiffAt ℝ ∞ (RadialChart.pd i f) p :=
  (Gauge.pd_smooth hf i).congr_of_eventuallyEq (pd_local (hf.of_le (by simp)) i)

lemma local_form (ha : ContDiffAt ℝ ∞ a p) : C1 (exterior a) p :=
  fun i j => ((local_pd (contDiffAt_pi.mp ha j) i).sub
    (local_pd (contDiffAt_pi.mp ha i) j)).differentiableAt (by simp)

lemma matrix_local (hg : SmoothAt g p) : ContDiffAt ℝ ∞ g p := by
  let f : (Index → Coord) →ₗ[ℝ] Mat := {
    toFun := fun a => Matrix.of a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hd : ContDiffAt ℝ ∞ (fun z i j => g z i j) p :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hg i)
  exact f.toContinuousLinearMap.contDiff.contDiffAt.comp p hd

def jet (g : Coord → Mat) (a : Coord → Coord) (z : Coord) : GaugeData.FirstJet :=
  (z,g z,(g z)⁻¹,a z,pdM g z,pdA a z)

lemma local_jet (hg : SmoothAt g p) (hu : IsUnit (g p)) (ha : ContDiffAt ℝ ∞ a p) :
    ContDiffAt ℝ ∞ (jet g a) p := by
  have hd : ContDiffAt ℝ ∞ (pdM g) p := contDiffAt_pi.mpr (fun i =>
    matrix_local (g := fun z => pdM g z i) (fun j k => local_pd (hg j k) i))
  have hv : ContDiffAt ℝ ∞ (pdA a) p := matrix_local
    (fun i j => local_pd (contDiffAt_pi.mp ha j) i)
  exact contDiffAt_id.prodMk ((matrix_local hg).prodMk ((matrix_local
    (inv_smooth hg hu)).prodMk (ha.prodMk (hd.prodMk hv))))

lemma local_wave (B : GaugeData) (hg : SmoothAt g p) (hu : IsUnit (g p)) :
    Two (B.C g) p := by
  intro i
  have h := local_jet hg hu (a := fun _ => 0) contDiffAt_const
  exact ((GaugeData.FirstJet.waveGauge_smooth B i).contDiffAt.comp p h).of_le (by simp)

lemma local_lorenz (B : GaugeData) (hg : SmoothAt g p) (hu : IsUnit (g p))
    (ha : ContDiffAt ℝ ∞ a p) :
    DifferentiableAt ℝ (B.Υ g a) p :=
  ((GaugeData.FirstJet.lorenzGauge_smooth B).contDiffAt.comp p
    (local_jet hg hu ha)).differentiableAt (by simp)

end Rechart

end NullPenrose.ShearedFit.RN.Pulse.Development
