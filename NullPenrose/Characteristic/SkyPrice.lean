module

public import NullPenrose.Characteristic.SkyCosts

/-!
# Generator energy in a boosted sky

The interior and exterior terms combine with the physical affine
arrival-time field. This identifies the corrected weighted generator
cost directly with the new characteristic data.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

open FittedMomentumCone

namespace Observer

variable (O : Observer) (S : Physical) (η : ℝ × ℝ)

lemma trace_pair (ω : ℝ × ℝ) :
    let x := n ω
    S.fitted.residual x ⬝ᵥ O.b x =
      S.fitted.bulk x ⬝ᵥ O.b x + (S.T x + S.u x) * (S.outerTrace x ⬝ᵥ O.b x) := by
  dsimp only
  rw [FittedMomentumCone.residual, add_dotProduct, S.fitted.boundary_eq, smul_dotProduct, smul_eq_mul,
    traceW, tproj_dot_tan (O.btan (n_unit _))]
  unfold n
  rw [S.fitted.R_eq]
  change _ + _ * (S.tail (S.T _) _ ⬝ᵥ _) = _
  rw [S.tail_at_graph]
  rfl

lemma flat_change {T u : ℝ} (hr : 0 < T + u) (m h g w d b a : ℝ) :
    a^3 * (m + T * (g / (T+u) - w) + T*u/(T+u)*b - d) +
      a^3 * (h - u*w + u/(T+u)*g + u^2/(T+u)*b) =
    a^3 * ((m+h) + (g - (d + (T+u)*w)) + u*b) := by
  field_simp
  ring

lemma flat_price :
    let ω := O.source η
    let x := n ω
    let b := O.b x
    (O.physical S).flatPrice η = O.factor η ^ 3 *
      (S.flatPrice ω + b ⬝ᵥ (tgrad S.u x - S.fitted.residual x) + S.u x * (b ⬝ᵥ b)) := by
  dsimp only
  rw [Physical.flatPrice, Physical.flatPrice, O.inner_cost, O.outer_cost,
    dotProduct_comm (O.b _) (_ - _), sub_dotProduct, O.trace_pair]
  exact flat_change (cap_pos S.toPolar _) _ _ _ _ _ _ _

lemma initial_radius :
    ((O.physical S).X η).r 0 =
      O.factor η * (S.X (O.source η)).r 0 := by
  change (O.ray S.toPolar η).r 0 = _
  rw [O.ray_r, zero_div]

lemma pressure :
    (O.physical S).p (n η) = O.factor η * S.p (n (O.source η)) := by
  change O.scale S.p (n η) = _
  rw [scale, O.x_eq]
  rfl

theorem ray_energy :
    let ω := O.source η
    let x := n ω
    let b := O.b x
    (O.physical S).rayEnergy η = O.factor η ^ 3 *
      (S.rayEnergy ω - S.u x + b ⬝ᵥ (tgrad S.u x - S.fitted.residual x) +
        S.u x * (b ⬝ᵥ b)) + O.factor η * S.u x := by
  dsimp only
  rw [Physical.rayEnergy, Physical.rayEnergy, O.initial_radius, O.flat_price,
    (O.physical S).radius, S.radius]
  change (O.physical S).u (n η) + _ * (O.physical S).p (n η) + _ =
    O.factor η ^ 3 * (S.u (n (O.source η)) +
      (S.X (O.source η)).r 0 ^ 2 * S.p (n (O.source η)) + _ - _ + _ + _) + _
  rw [O.delay, O.pressure]
  ring

end Observer

end

end NullPenrose.ShearedFit
