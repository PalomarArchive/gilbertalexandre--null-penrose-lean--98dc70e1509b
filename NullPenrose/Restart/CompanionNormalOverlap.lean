module

public import NullPenrose.Restart.CompanionMomentumOverlap

/-!
# Transformation of the transverse expansion in both angular charts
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

namespace Companion


namespace Seed.Matched
variable {C : Bool → Seed} (H : Matched C)
include H


lemma cross (ν : ℝ) : Weight (fun i => (C i).crossSource ν) := by
  have hd := H.shift.div (fun i => (C i).smooth_x) (fun i => (C i).smooth_y)
  intro i j p h
  have hf := (factor_pos i j p).ne'
  have ha := ((C j).area_pos (Φ i j p)).ne'
  simp only [crossSource,hd h,H.shift.norm_sq h,H.curvature h,H.electric h,
    H.magnetic.sq h,H.area h]
  field_simp

theorem normal (ν : ℝ) : Weight (fun i => (C i).normal ν) := by
  intro i j p h
  simp only [Seed.normal,initial,H.base h,H.next h,(H.cross ν).integrated h]
  ring

end Seed.Matched
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
