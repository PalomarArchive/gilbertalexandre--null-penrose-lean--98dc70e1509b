module

public import NullPenrose.Characteristic.GaugeMap

/-!
# Affine-normalized Gaussian-null coordinates

Both generator and transverse geodesic conditions are consequences of
the chosen map. No conditions on the old transverse second derivatives
are needed.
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

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

namespace Input

variable (I : Input)

open Gaussian.Normal

def pulled : Raw := I.map.pullback I.M

lemma pulled_C3 : ContDiff ℝ 3 I.pulled.g :=
  I.map.pullback_C3 (I.regular.of_le (by norm_num))

lemma origin {z : Base} (hz : z ∈ tube I.A.screen.T) (a b : Event) :
    I.pulled.g (atH z) a b = -(a.1 * b.2.1 + a.2.1 * b.1) +
      tangentPart z.2 (I.A.screen.q z) b.2.2 ⬝ᵥ a.2.2 := by
  change I.M.g (I.map.f (atH z)) (I.map.D (atH z) (proj z.2 a))
    (I.map.D (atH z) (proj z.2 b)) = _
  rw [I.map_center,I.derivative_eq,I.derivative_eq,
    L_pair hz (Collar.proj_tan hz.1 a) (Collar.proj_tan hz.1 b),
    tangentPart_apply,Angular.dot_projection]
  rfl

lemma normalizedFrame : I.pulled.HorizonFrame I.A.screen.T := by
  refine ⟨I.A.screen.time.continuous,I.A.screen.hT,fun z hz => ⟨hz.1,?_,?_⟩⟩
  · intro a
    simp [I.origin hz,ell]
  · intro a
    simp [I.origin hz,other]

lemma incoming_zero {z : Base} (hz : z ∈ tube I.A.screen.T) {a : Event} (ha : Tan z.2 a) :
    I.pulled.K (atH z) other other a = 0 := by
  rw [pulled,(I.map_at hz.1).other_symbol I.M ha,I.derivative_other,I.derivative_eq,
    I.map_center,I.second_other,map_sub,sub_apply,map_smul,smul_apply,N,
    I.M.normal _ (split hz).hx,smul_zero,sub_zero]
  exact incoming hz ha

lemma outgoing_zero {z : Base} (hz : z ∈ tube I.A.screen.T) {a : Event} (ha : Tan z.2 a) :
    I.pulled.K (atH z) ell ell a = 0 := by
  rw [pulled,(I.map_at hz.1).ell_symbol I.M ha,I.derivative_eq,I.derivative_eq,I.L_ell,
    I.map_center,I.second_ell]
  exact outgoing hz ha

/-- Gaussian-null coordinates with the prescribed terminal normalization.
The metric is an actual pullback on a neighborhood of the horizon. -/
def chart : Chart where
  S := I.A.screen
  M := I.pulled
  origin _ hz := I.origin hz
  adapted _ hz := I.normalizedFrame.adapted hz (fun _ h => I.incoming_zero hz h)
  affine _ hz := I.normalizedFrame.affine hz (I.outgoing_zero hz (other_tan _))
  torsion_C2 := I.pulled.torsion_smooth I.pulled_C3
  transverse_C2 := I.pulled.transverse_smooth I.pulled_C3

theorem terminal (x : V3) (hx : x ∈ S2) :
    I.map.f (atH (I.chart.S.T x,x)) = atH (I.endTime (I.φ x),I.φ x) := by
  rw [I.map_center,center,oldBase,← I.cut x hx]
  have he : I.τ (I.chart.S.T x,x) = I.A.T x := I.A.clock.lapse.old_time _ _
  rw [he]

theorem initial (x : V3) :
    I.map.f (atH (0,x)) = atH (0,I.φ x) := by
  rw [I.map_center,center,oldBase,τ,I.A.clock.lapse.old_zero]

end Input

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
