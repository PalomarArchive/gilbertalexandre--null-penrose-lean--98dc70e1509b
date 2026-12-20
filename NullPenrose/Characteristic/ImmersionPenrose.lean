module

public import NullPenrose.Characteristic.ImmersionSegment
public import NullPenrose.Characteristic.CutUniformized

/-!
# Finite Penrose inequality for parametrized null immersions in four dimensions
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

namespace Immersion

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open NullPenrose.ShearedFit.Horizon.Gaussian.Affine FiniteInequality

namespace Data
variable (D : Data E)

lemma terminal_pair (x u v : V3) :
    D.segment.geometry.terminal x v ⬝ᵥ u =
      D.M.g (D.S.e (D.T x,x))
        (D.S.angular (D.T x,x) (tproj x u)) (D.S.angular (D.T x,x) (tproj x v)) := by
  rw [Affine.Geometry.terminal_eq]
  change D.M.g (D.S.extend.f (atH (D.T x,x)))
    (D.S.extend.push (atH (D.T x,x)) (horizontal u))
    (D.S.extend.push (atH (D.T x,x)) (horizontal v)) = _
  rw [D.S.on_sheet,D.S.pushed,D.S.pushed]
  simp [horizontal]

lemma terminal_regular (hg : ContDiff ℝ 9 D.M.g) (he : ContDiff ℝ 10 D.S.e)
    (ht : ContDiff ℝ 9 D.T) : ContDiff ℝ 9 D.segment.geometry.terminal := by
  have hz := ht.prodMk (contDiff_id (E := V3))
  have hd : ContDiff ℝ 9 (fderiv ℝ D.S.e) := he.fderiv_right (by norm_num)
  have ha (v : V3) : ContDiff ℝ 9 (fun x => D.S.angular (D.T x,x) (tproj x v)) :=
    (hd.comp hz).clm_apply (contDiff_const.prodMk (contDiff_tproj contDiff_id contDiff_const))
  refine contDiff_clm_apply_iff.mpr fun v => contDiff_pi.mpr fun i => ?_
  have hp (x : V3) := D.terminal_pair x (Pi.single i 1) v
  simp only [dotProduct_single,mul_one] at hp
  simp only [hp]
  exact ((hg.comp ((he.of_le (by norm_num : (9 : WithTop ℕ∞) ≤ 10)).comp hz)).clm_apply
    (ha _)).clm_apply (ha v)

variable [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 4)
include hd

lemma admissible {ν : ℝ} (h : ∀ z ∈ tube D.T, D.S.DominantAt D.M ν z) :
    D.segment.geometry.EnergyCondition ν := by
  intro z hz
  have H := D.null z hz
  obtain ⟨u,v,ht⟩ := H.pair
  exact ⟨_,_,ht,fun _ ha => H.transfer hd (h z hz) ht ha.1 ha.2.1 ha.2.2.1 ha.2.2.2⟩

/-- No ambient metric component is prescribed in the chosen coordinates.
The causal energy hypothesis tests the Einstein tensor in those coordinates,
and uniformization of the terminal graph is part of the conclusion. -/
theorem penrose (hg : ContDiff ℝ 9 D.M.g) (he : ContDiff ℝ 10 D.S.e)
    (ht : ContDiff ℝ 9 D.T) {ν : ℝ} (hν : 0 ≤ ν)
    (h : ∀ z ∈ tube D.T, D.S.DominantAt D.M ν z) :
    ∃ S : Sky D.segment.geometry,
      Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν D.segment.geometry.aC ^ 2) ≤ S.energy ν ∧
      (S.energy ν = Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν D.segment.geometry.aC ^ 2) ↔
        ∃ v : V3, ∃ t : ℝ, v ⬝ᵥ v = 1 ∧ S.normalized.Rest ν v t) :=
  D.segment.finite (D.terminal_regular hg he ht) hν (D.admissible hd h)

end Data

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
