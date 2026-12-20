module

public import NullPenrose.Restart.GaugeNaturalSystem
public import NullPenrose.Restart.CornerStereoSources
public import NullPenrose.Restart.CornerEinsteinGauge
public import NullPenrose.Characteristic.QuasilinearWaveUnique

/-!
# The full fourteen-component field under a stereographic transition
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Function Matrix
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat)
open Quasilinear.Wave Einstein

variable {i j k : Bool} {q : Slice} {p : Spacetime} {u : Slice → Value}

lemma pull_symm (J : Mat) (y : Value) : (Rechart.pull J (metricL y)).IsSymm := by
  unfold Rechart.pull Matrix.IsSymm
  rw [transpose_mul,transpose_mul,transpose_transpose,metric_symm y,Matrix.mul_assoc]

/-- Restrict the Jacobian action to the symmetric metric components. -/
def packed (J : Mat) : Value →L[ℝ] Value := LinearMap.toContinuousLinearMap
  { toFun := fun y => pair _ (pull_symm J y) (Jᵀ *ᵥ potentialL y)
    map_add' := by
      intro v w
      apply value_ext
      · intro a b
        change metricL (pair _ _ _) a b = metricL (pair _ _ _ + pair _ _ _) a b
        rw [metric_pair,map_add,map_add,metric_pair,metric_pair]
        simp only [Rechart.pull,Matrix.mul_add,Matrix.add_mul]
      · intro a
        change (Jᵀ *ᵥ potentialL (v + w)) a = ((Jᵀ *ᵥ potentialL v) + (Jᵀ *ᵥ potentialL w)) a
        rw [map_add,Matrix.mulVec_add]
    map_smul' := by
      intro c v
      apply value_ext
      · intro a b
        change metricL (pair _ _ _) a b = metricL (c • pair _ _ _) a b
        rw [metric_pair,map_smul,map_smul,metric_pair]
        simp only [Rechart.pull,Matrix.mul_smul,Matrix.smul_mul]
      · intro a
        change (Jᵀ *ᵥ potentialL (c • v)) a = (c • (Jᵀ *ᵥ potentialL v)) a
        rw [map_smul,Matrix.mulVec_smul] }

lemma metric_packed (J : Mat) (y : Value) :
    metricL (packed J y) = Rechart.pull J (metricL y) := metric_pair _ (pull_symm J y) (Jᵀ *ᵥ potentialL y)

lemma potential_packed (J : Mat) (y : Value) :
    potentialL (packed J y) = Jᵀ *ᵥ potentialL y := rfl

def action (i j : Bool) (q : Slice) : Value →L[ℝ] Value :=
  packed (jacMat (Φ i j) (toChart q))

lemma metric_transfer (i j : Bool) (u : Slice → Value) :
    metric (transfer (cover.change i j) (action i j) u) = pullMetric (Φ i j) (metric u) := by
  funext p
  rw [metric,transfer,action,to_from,metric_packed,pullMetric,metric,Φ,from_to]
  rfl

lemma potential_transfer (i j : Bool) (u : Slice → Value) :
    potential (transfer (cover.change i j) (action i j) u) =
      Rechart.pullOne (Φ i j) (potential u) := by
  funext p
  rw [potential,transfer,action,to_from,potential_packed,Rechart.pullOne,potential,Φ,from_to]

end NullPenrose.Characteristic.Goursat.Chart.Stereo
