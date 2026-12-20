module

public import NullPenrose.Restart.CompanionIntegration

/-!
# The logarithmic derivative and the curvature density in stereographic coordinates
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


open LongLeg (radial_axes scale_along)

variable {a : Bool → Coord → ℝ}

theorem Weight.generator (ha : Weight a) (hs : ∀ i, ContDiff ℝ ∞ (a i)) :
    Weight (fun i => pd 1 (a i)) := by
  intro i j p h
  have he : (fun t => a i (update p 1 t)) =
      fun t => factor i j p * a j (update (Φ i j p) 1 t) := by
    funext t
    rw [ha (radial_axes.update_domain h t),factor_update,radial_axes.update_Φ]
  change pd 1 (a i) p = factor i j p * pd 1 (a j) (Φ i j p)
  rw [pd,he,← radial_axes.param i j p]
  exact ((pd_spec (hs j) (Φ i j p) 1).const_mul _).deriv

def hemisphere (p : Coord) := σ (p 2) (p 3)
def roundLog (p : Coord) := 2 * Real.log (hemisphere p)

lemma hemisphere_pos (p : Coord) : 0 < hemisphere p := scale_pos _ _

lemma smooth_roundLog : ContDiff ℝ ∞ roundLog :=
  contDiff_const.mul (Stereo.scale_smooth.log fun p => (hemisphere_pos p).ne')

lemma round_first (k : Index) (hk : k = 2 ∨ k = 3) :
    pd k roundLog = fun p => -2 * p k * hemisphere p := by
  funext p
  have hs := (hemisphere_pos p).ne'
  change deriv (fun t => 2 * Real.log (hemisphere (update p k t))) (p k) = _
  have he : hemisphere (update p k (p k)) ≠ 0 := by rwa [update_eq_self]
  unfold hemisphere
  rw [(((scale_along p k hk).log he).const_mul (2:ℝ)).deriv,update_eq_self]
  change 2 * (-p k * hemisphere p ^ 2 / hemisphere p) = -2 * p k * hemisphere p
  field_simp

lemma round_second (k : Index) (hk : k = 2 ∨ k = 3) (p : Coord) :
    pd k (pd k roundLog) p = -2 * hemisphere p + 2 * p k ^ 2 * hemisphere p ^ 2 := by
  rw [round_first k hk,pd]
  simp only [update_self]
  have hd := (((hasDerivAt_id' (p k)).const_mul (-2 : ℝ)).fun_mul (scale_along p k hk)).deriv
  unfold hemisphere
  rw [hd,update_eq_self]
  ring

lemma round_curvature (p : Coord) :
    pd 2 (pd 2 roundLog) p + pd 3 (pd 3 roundLog) p = -2 * hemisphere p ^ 2 := by
  rw [round_second 2 (Or.inl rfl),round_second 3 (Or.inr rfl)]
  unfold hemisphere σ
  have hp : 0 < 1 + p 2 ^ 2 + p 3 ^ 2 := by positivity
  field_simp
  ring
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
