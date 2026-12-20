module

public import NullPenrose.Characteristic.CutPenrose
public import NullPenrose.Uniformization.GlobalUniformization

/-!
# Construction on a general spacelike terminal cut

The metric on the terminal cut determines an admissible sky via
global uniformization, with no smallness or distortion assumption.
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

open FiniteInequality

namespace Geometry

variable (G : Geometry)

lemma terminal_positive (x : V3) (hx : x ∈ S2) (v : V3) (hv : v ⬝ᵥ x = 0) (hn : v ≠ 0) :
    0 < G.terminal x v ⬝ᵥ v := by
  rw [G.terminal_eq]
  exact G.spacelike (G.T x,x) ⟨hx,(G.frame.pos x hx).le,le_rfl⟩ v hv hn

lemma regular_terminal (hg : ContDiff ℝ 9 G.M.g) (ht : ContDiff ℝ 9 G.T) :
    ContDiff ℝ 9 G.terminal :=
  induced_smooth (fun _ => horizontal)
    (fun _ => ⟨horizontal_add,fun r v => horizontal_smul v r⟩)
    (fun _ => contDiff_const) (hg.comp (atH_smooth.comp (ht.prodMk contDiff_id)))

theorem uniformize (ht : ContDiff ℝ 9 G.terminal) : Nonempty (Sky G) := by
  obtain ⟨φ,hφ,hb,he⟩ := NullPenrose.Uniformization.Global.uniformization_six G.terminal ht
    (fun x _ u v _ _ => G.terminal_symm x u v) G.terminal_positive
  refine ⟨φ,hφ,hb,fun x hx => ?_⟩
  obtain ⟨r,hr,hh⟩ := he x hx
  refine ⟨r,hr,fun u v hu hv => ?_⟩
  rw [← G.terminal_eq,G.terminal_symm]
  exact hh u v hu hv

end Geometry

namespace Segment

variable (D : Segment)

theorem finite (ht : ContDiff ℝ 9 D.geometry.terminal) {ν : ℝ} (hν : 0 ≤ ν)
    (he : D.geometry.EnergyCondition ν) :
    ∃ S : Sky D.geometry,
      Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν D.geometry.aC ^ 2) ≤ S.energy ν ∧
      (S.energy ν = Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν D.geometry.aC ^ 2) ↔
        ∃ v : V3, ∃ t : ℝ, v ⬝ᵥ v = 1 ∧ S.normalized.Rest ν v t) := by
  obtain ⟨S⟩ := D.geometry.uniformize ht
  exact ⟨S,D.penrose S he hν,D.rigidity S he hν⟩

end Segment

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
