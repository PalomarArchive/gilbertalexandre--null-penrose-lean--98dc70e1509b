module

public import NullPenrose.Restart.ShortLegCorner
public import NullPenrose.Restart.CompanionMatch

/-!
# Conformal corner data from the outgoing radial leg

The two stereographic seeds are related by the round area Jacobian
and the covector rule for the prescribed incoming radiation.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg
open NullPenrose.Characteristic.Goursat.Chart
open Stereo

variable {i j : Bool} {p : Coord}

namespace LongLeg.Data
open Companion

theorem seed_matched (D : Data) : Seed.Matched D.seed := by
  constructor
  · intro i j p _
    change D.r₀^2 * σ (p 2) (p 3)^2 =
      Companion.factor i j p * (D.r₀^2 * σ (Φ i j p 2) (Φ i j p 3)^2)
    rw [mul_left_comm (Companion.factor i j p),factor_mul]
  · exact fun _ _ _ h => (D.seed_p_change h).symm
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ h => (D.seed_P_change h).symm
  · intro i j p _
    simp [seed]
  · intro i j p h
    have he (r : Index) := congrFun (D.seed_eta_change h) r
    constructor
    · simpa [Rechart.pullOne_apply,Fin.sum_univ_four,seed_eta] using he 2
    · simpa [Rechart.pullOne_apply,Fin.sum_univ_four,seed_eta] using he 3

end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
