module

public import NullPenrose.ShearedComplete.MaxwellMomentum
public import NullPenrose.ShearedComplete.MetricRigidity

/-!
# The Maxwell constraints expressed in the original section metric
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



namespace ScreenMetric

open RN.Maxwell
open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)
open RN.Maxwell.Field
open RN
open Observer (n_unit)

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))
    (D : Maxwell.Field) (ω : RN.Angle) {s : ℝ}

local notation "P" => S.induced W e p hW he hp hd hp₀

lemma induced_graph : ((P).X ω).T = S.T (sky ω) := (P).graph ω

lemma induced_volume (hs : s ∈ Icc 0 (S.T (sky ω))) :
    (P).q (s,sky ω) = S.rawVolume (s,sky ω) :=
  S.q_volume (S.convergence hd) ω hs

lemma induced_metric (hs : s ∈ Icc 0 (S.T (sky ω))) :
    (E ((P).X ω) s)ᵀ * E ((P).X ω) s = skyBlock S.q ω s :=
  (S.realizes (S.convergence hd) ω hs).1

lemma induced_focus (hs : s ∈ Icc 0 (S.T (sky ω))) :
    ((P).X ω).j s = S.j ω s :=
  (S.realizes (S.convergence hd) ω hs).2.1

lemma induced_mixed (hs : s ∈ Icc 0 (S.T (sky ω))) :
    project (axes ω) ((P).Jm s (sky ω)) = S.Jm W ω s :=
  S.sheet_current W e (fun x => p (0,x)) hW he
    (hp.comp (continuous_const.prodMk continuous_id)) ω hd hp₀ hs

lemma induced_raised (hs : s ∈ Icc 0 (S.T (sky ω))) (V : Base → V3) :
    (P).hInv (s,sky ω) (V (s,sky ω)) = S.rawJ V (s,sky ω) := by
  have h : s ∈ Icc 0 ((P).X ω).T := ((P).graph ω).symm ▸ hs
  refine tangent_ext (axes_frame ω) ((P).hInv_tan (n_unit ω) _ _) ?_ ?_
  · erw [rawJ,smul_dotProduct,adj_tangent (n_unit ω),smul_zero]
  · erw [(P).hInv_project ω h,rawJ,project_smul,adj_project (axes_frame ω)]
    change _ = _ • (adj (skyBlock S.q ω s) *ᵥ _)
    erw [← S.induced_metric W e p hW he hp hd hp₀ ω hs,adj_gram,
      ← S.induced_volume W e p hW he hp hd hp₀ ω hs,(P).q_det ω h, Matrix.smul_mulVec]

lemma induced_norm (hs : s ∈ Icc 0 (S.T (sky ω))) (v : V3) :
    normSq (P) (s,sky ω) v =
    (inverse (skyBlock S.q ω s) *ᵥ project (axes ω) v) ⬝ᵥ project (axes ω) v := by
  have h : s ∈ Icc 0 ((P).X ω).T := ((P).graph ω).symm ▸ hs
  rw [← S.induced_metric W e p hW he hp hd hp₀ ω hs,
    Parallel.norm_sq (det_E_pos _ hs.1).ne']
  exact (P).hInv_square ω h v

def starTrace (z : Base) := crossProduct z.2 (S.rawJ D.t z)

lemma induced_star (hs : s ∈ Icc 0 (S.T (sky ω))) :
    D.star (P) (s,sky ω) = S.starTrace D (s,sky ω) := by
  rw [Maxwell.Field.star,S.induced_raised W e p hW he hp hd hp₀ ω hs D.t]
  rfl

/-- The energy condition recovers the matter tensor after removing the
electric, magnetic and radiative components in the same spacetime frame. -/
def remaining (ω : RN.Angle) (s : ℝ) : Prop :=
  let z := (s,sky ω)
  let A := inverse (skyBlock S.q ω s)
  let T := project (axes ω) (D.t z)
  let U := project (axes ω) (S.starTrace D z)
  let I := S.Jm W ω s - (2:ℝ) • (D.p z • T - D.b z • U)
  let j := S.j ω s - (A *ᵥ T) ⬝ᵥ T
  let b := e z - (D.p z ^ 2 + D.b z ^ 2)
  0 ≤ j ∧ 0 ≤ b ∧ (A *ᵥ I) ⬝ᵥ I ≤ 4 * j * b

theorem induced_DEC (hs : s ∈ Icc 0 (S.T (sky ω))) :
    D.matterDEC (P) ω s ↔ S.remaining W e D ω s := by
  dsimp only [matterDEC,remaining,remainingJ]
  rw [S.induced_focus W e p hW he hp hd hp₀ ω hs,
    S.induced_norm W e p hW he hp hd hp₀ ω hs,S.induced_norm W e p hW he hp hd hp₀ ω hs,
    S.induced_star W e p hW he hp hd hp₀ D ω hs,project_sub,project_smul,
    project_sub,project_smul,project_smul,S.induced_mixed W e p hW he hp hd hp₀ ω hs]
  rfl

end ScreenMetric

end

end NullPenrose.ShearedFit
