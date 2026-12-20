module

public import NullPenrose.ShearedComplete.MaxwellObserver

/-!
# The two graph fluxes have conformal weight two
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

namespace Gauge

open Observer

variable (O : Observer)

open NullPenrose.ShearedFit.RN.Maxwell.Field

variable (S : Physical)
variable (D : Field)

theorem boost_charge : (field O S D).Q (O.physical S) = D.Q S :=
  initial O S (F := current (D.star S)) D.hp (Horizon.cross_smooth (D.smooth_star S) contDiff_snd)

theorem boost_magnetic :
    (field O S D).magneticCharge (O.physical S) = D.magneticCharge S :=
  initial O S (F := current D.t) D.hb (Horizon.cross_smooth D.ht contDiff_snd)

theorem boost_total : (field O S D).totalCharge (O.physical S) = D.totalCharge S := by
  rw [totalCharge,boost_charge,boost_magnetic,totalCharge]

theorem time (η : Angle) :
    (O.physical S).T (n η) = O.factor η * S.T (n (O.source η)) := by
  change O.scale S.T (n η) = _
  rw [scale,O.x_eq]
  rfl

theorem trace_push (p : Screen.Base → ℝ) (u v : Screen.Base → V3) (η : Angle)
    (he : u ((O.physical S).T (n η),n η) = O.push v ((O.physical S).T (n η),n η)) :
    Field.trace (O.physical S) (carried O S p (current v)) u (n η) =
      O.factor η ^ 2 * Field.trace S p v (n (O.source η)) := by
  let T := (O.physical S).T (n η)
  let x := n (O.source η)
  have hT : T = ((O.physical S).X η).T := ((O.physical S).graph η).symm
  have hs : T ∈ Icc 0 ((O.physical S).X η).T :=
    ⟨((O.physical S).positive _ (n_unit η)).le,hT.le⟩
  have ht : T / O.factor η = S.T x := by
    rw [show T = _ from time O S η,mul_div_cancel_left₀ _ (O.pos η).ne']
  have hh : current u T (n η) = O.U x (current v (S.T x) x) := by
    change crossProduct _ _ = _
    rw [show u (T,n η) = _ from he,← current, push_cross,
      ← O.y_eq η,push_y O _ (n_unit _)]
    rw [O.y_eq η]
    change O.U x (current v (T / O.factor η) x) = _
    rw [ht]
  have h₁ := current_tan u T (n η)
  have h₂ := current_tan v (S.T x) x
  change density _ _ T (n η) + fderiv ℝ (O.physical S).T (n η) (current u T (n η)) = _
  rw [density_eq O S _ _ η hs,ht,← tgrad_dot_tan h₁,hh]
  have hl : tgrad (O.physical S).T (n η) ⬝ᵥ O.U x (current v (S.T x) x) =
      O.factor η ^ 2 * ((tgrad S.T x + S.T x • O.b x) ⬝ᵥ current v (S.T x) x) := by
    rw [← show O.y x = n η from O.y_eq η]
    exact O.slope S.time (n_unit (O.source η)) _
  rw [hl,add_dotProduct,tgrad_dot_tan h₂,smul_dotProduct,smul_eq_mul,Field.trace]
  dsimp only [x]
  ring

theorem boost_ge (η : Angle) :
    (field O S D).ge (O.physical S) (n η) = O.factor η ^ 2 * D.ge S (n (O.source η)) :=
  trace_push O S D.p _ _ η (star_push O S D η ⟨((O.physical S).positive _ (n_unit η)).le,
    ((O.physical S).graph η).ge⟩)

theorem boost_gm (η : Angle) :
    (field O S D).gm (O.physical S) (n η) = O.factor η ^ 2 * D.gm S (n (O.source η)) :=
  trace_push O S D.b _ D.t η rfl

theorem boost_H (η : Angle) :
    (field O S D).H (O.physical S) (n η) = O.factor η ^ 4 * D.H S (n (O.source η)) := by
  rw [H,boost_ge,boost_gm,H]
  ring

end Gauge

end Maxwell

end RN


end

end NullPenrose.ShearedFit
