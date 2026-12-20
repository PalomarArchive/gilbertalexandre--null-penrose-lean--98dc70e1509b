module

public import NullPenrose.Restart.CompanionChart
public import NullPenrose.Restart.CompanionStrip

/-!
# Compatibility of the free incoming fields in the two coordinate charts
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


namespace Seed

structure Matched (C : Bool → Seed) : Prop where
  base : Weight (fun i => (C i).s)
  out : ScalarLaw (fun i => (C i).p)
  next : ScalarLaw (fun i => (C i).θ)
  charge : ScalarLaw (fun i => (C i).P)
  angular : Covector (fun i => (C i).a) (fun i => (C i).b)
  radiation : Covector (fun i => (C i).e) (fun i => (C i).f)
end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
