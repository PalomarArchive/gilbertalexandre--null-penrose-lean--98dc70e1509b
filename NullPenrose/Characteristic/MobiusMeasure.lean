module

public import NullPenrose.Characteristic.MobiusFlux

/-!
# Area formula for a transition between skies

The argument uses the Gram determinant, so it treats both orientations
of the terminal labels.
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

namespace Mobius

open NullPenrose.Uniformization.CK (frame_at)
open NullPenrose.Uniformization.Bondi.AngularMeasure
open NullPenrose.SphereGreenOperator (skyMeasure)

namespace Relates

variable {G : Geometry} {A B : Sky G} {C : Conformal} (h : Relates A B C.f)
include h

def homeo := B.homeo.trans A.homeo.symm

lemma on_sphere (x : Sph) : pt (homeo (A := A) (B := B) x) = C.f (pt x) := by
  apply A.bij.injOn (pt_mem_S2 _) (C.maps (pt_mem_S2 x))
  rw [h.label _ (pt_mem_S2 x),← A.homeo_eq,← B.homeo_eq]
  simp [homeo]

theorem measure :
    MeasurePreserving (homeo (A := A) (B := B))
      (skyMeasure.withDensity fun x => ENNReal.ofReal (C.k (pt x) ^ 2)) skyMeasure := by
  refine change_of_sky h.on_sphere (fun _ => C.smooth.differentiable (by norm_num) _)
    (((C.scale.continuous.comp continuous_pt).pow 2).measurable) (fun _ => sq_nonneg _) ?_
  intro x
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  refine ⟨u,v,F,?_⟩
  dsimp only
  rw [C.law _ F.hxx _ _ F.hux F.hux,C.law _ F.hxx _ _ F.hvx F.hvx,
    C.law _ F.hxx _ _ F.hux F.hvx,F.hu,F.hv,F.huv]
  ring

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem integral {f : V3 → Y} (hf : Continuous f) :
    (∫ x, f (pt x) ∂skyMeasure) =
      ∫ x, (C.k (pt x) ^ 2) • f (C.f (pt x)) ∂skyMeasure := by
  have ht := (show Continuous (fun x => f (pt x)) from hf.comp continuous_pt).aestronglyMeasurable (μ := skyMeasure)
  rw [← h.measure.map_eq] at ht
  conv_lhs => rw [← h.measure.map_eq]
  rw [integral_map h.measure.measurable.aemeasurable ht,
    integral_withDensity_eq_integral_toReal_smul
      ((show Continuous (fun x => C.k (pt x)^2) from
        (C.scale.continuous.comp continuous_pt).pow 2).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),h.on_sphere]

theorem change {f : V3 → Y} (hf : Continuous f) :
    (∫ ω : ℝ × ℝ, f (nVec ω.1 ω.2) ∂skyProb) =
    ∫ ω : ℝ × ℝ, C.k (nVec ω.1 ω.2) ^ 2 • f (C.f (nVec ω.1 ω.2)) ∂skyProb := by
  have hi := h.integral hf
  have hg : Continuous (fun x => C.k (pt x) ^ 2 • f (C.f (pt x))) :=
    ((C.scale.continuous.comp continuous_pt).pow 2).smul
      (hf.comp (C.smooth.continuous.comp continuous_pt))
  rw [skyMeasure,integral_map continuous_skyPt.measurable.aemeasurable
    (show Continuous (fun x => f (pt x)) from hf.comp continuous_pt).aestronglyMeasurable,
    integral_map continuous_skyPt.measurable.aemeasurable hg.aestronglyMeasurable] at hi
  exact hi

end Relates

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
