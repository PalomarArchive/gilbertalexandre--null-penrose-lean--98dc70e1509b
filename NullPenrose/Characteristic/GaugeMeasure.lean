module

public import NullPenrose.Characteristic.GaugeSky
public import NullPenrose.Uniformization.SkyRadialJacobian

/-!
# The actual sphere measure under the sky change

The continuous bijection on the unit sphere is a homeomorphism.
Its Jacobian is the positive square root of the Gram determinant
of the angular differential, with either orientation allowed.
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

namespace Sky

variable {G : Geometry} (S : Sky G)

open NullPenrose.Uniformization.CK (lift lift_pt frame_at)
open NullPenrose.Uniformization.Bondi.AngularMeasure
open NullPenrose.SphereGreenOperator (skyMeasure)

def onSphere (x : Sph) : Sph := ⟨lift (S.φ (pt x)),by
  obtain ⟨p,hp⟩ := Relabel.unit (S.sky (pt_mem_S2 x))
  rw [← hp,lift_pt]
  exact p.property⟩

lemma onSphere_eq (x : Sph) : pt (S.onSphere x) = S.φ (pt x) := rfl

lemma onSphere_cont : Continuous S.onSphere :=
  (lift.continuous.comp (S.smooth.continuous.comp continuous_pt)).subtype_mk _

lemma onSphere_bij : Bijective S.onSphere := by
  constructor
  · intro x y h
    exact sph_ext (S.bij.injOn (pt_mem_S2 x) (pt_mem_S2 y) (congrArg pt h))
  · intro y
    obtain ⟨x,hx,he⟩ := S.bij.surjOn (pt_mem_S2 y)
    obtain ⟨p,hp⟩ := Relabel.unit hx
    exact ⟨p,sph_ext ((S.onSphere_eq _).trans ((congrArg S.φ hp).trans he))⟩

def homeo : Sph ≃ₜ Sph :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective S.onSphere S.onSphere_bij)
    S.onSphere_cont

lemma homeo_eq (x : Sph) : pt (S.homeo x) = S.φ (pt x) := rfl

def gram (x : V3) : Endo := (dual (S.angular x)).comp (S.angular x)

lemma gram_C5 : ContDiff ℝ 5 S.gram := (smooth_dual S.angular_C5).clm_comp S.angular_C5

lemma gram_pair (x u v : V3) :
    S.gram x v ⬝ᵥ u = S.angular x u ⬝ᵥ S.angular x v := by
  rw [gram,ContinuousLinearMap.comp_apply,dual_dot]

def jac (x : Sph) : ℝ := Real.sqrt (Screen.det (pt x) (tangentPart (pt x) (S.gram (pt x))))

lemma jac_cont : Continuous S.jac :=
  (Screen.det_smooth contDiff_id (smooth_tangentPart contDiff_id S.gram_C5)).continuous.sqrt.comp
    continuous_pt

lemma jac_sq (x : Sph) {u v : V3} (F : Frame u v (pt x)) :
    (S.angular (pt x) u ⬝ᵥ S.angular (pt x) u) * (S.angular (pt x) v ⬝ᵥ S.angular (pt x) v)
      - (S.angular (pt x) u ⬝ᵥ S.angular (pt x) v)^2 = S.jac x ^ 2 := by
  let U := ![u,v]
  have hf : Frame (U 0) (U 1) (pt x) := F
  have hp : ∀ w : V3, w ⬝ᵥ pt x = 0 → w ≠ 0 → 0 < S.gram (pt x) w ⬝ᵥ w := by
    intro w hw hne
    rw [S.gram_pair]
    exact lt_of_le_of_ne (dot_self_nonneg' _)
      (Ne.symm (dotProduct_self_eq_zero.not.mpr (S.A_ne F.hxx hw hne)))
  rw [jac,det_block hf,Real.sq_sqrt (positive_block hf hp).1.le,Matrix.det_fin_two]
  change _ = (S.gram (pt x) u ⬝ᵥ u) * (S.gram (pt x) v ⬝ᵥ v) -
    (S.gram (pt x) v ⬝ᵥ u) * (S.gram (pt x) u ⬝ᵥ v)
  rw [S.gram_pair,S.gram_pair,S.gram_pair,S.gram_pair,
    dotProduct_comm (S.angular (pt x) v) (S.angular (pt x) u),pow_two]

theorem measure :
    MeasurePreserving S.homeo
      (skyMeasure.withDensity fun x => ENNReal.ofReal (S.jac x)) skyMeasure := by
  refine change_of_sky S.homeo_eq (fun _ => S.smooth.differentiable (by norm_num) _)
    S.jac_cont.measurable (fun _ => Real.sqrt_nonneg _) ?_
  intro x
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  exact ⟨u,v,F,S.jac_sq x F⟩

theorem integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Sph → Y} (hf : Continuous f) :
    (∫ x, f x ∂skyMeasure) = ∫ x, S.jac x • f (S.homeo x) ∂skyMeasure := by
  have ht := hf.aestronglyMeasurable (μ := skyMeasure)
  rw [← S.measure.map_eq] at ht
  conv_lhs => rw [← S.measure.map_eq]
  rw [integral_map S.measure.measurable.aemeasurable ht,
    integral_withDensity_eq_integral_toReal_smul S.jac_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hn (x : Sph) : 0 ≤ S.jac x := Real.sqrt_nonneg _
  simp only [ENNReal.toReal_ofReal (hn _)]

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
