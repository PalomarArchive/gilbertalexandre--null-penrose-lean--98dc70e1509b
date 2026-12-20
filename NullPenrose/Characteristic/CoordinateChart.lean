module

public import NullPenrose.Characteristic.CoordinateCovariance

/-!
# Centred maps on the sphere

Precompose the hemisphere coordinates with the linear projection
onto the tangent space at the centre. This gives an actual map into
the sphere on an open neighbourhood of zero in the ambient space.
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

open Gaussian.Normal

def projectAt (y : Event) : Event →L[ℝ] Event :=
  LinearMap.toContinuousLinearMap {
    toFun := proj y.2.2
    map_add' := by
      intro a b
      simp [proj,← tangentMap_apply]
    map_smul' := by
      intro r a
      simp [proj,← tangentMap_apply]
  }

lemma project_eq {y a : Event} (ha : Tan y.2.2 a) : projectAt y a = a := Collar.proj_eq ha

lemma project_C4 (a : Event) : ContDiff ℝ 4 (fun y => projectAt y a) :=
  contDiff_const.prodMk (contDiff_const.prodMk
    (contDiff_tproj (contDiff_snd.comp contDiff_snd) contDiff_const))

def localMap (y : Event) := Normal.point y ∘ projectAt y

lemma local_zero (y : Event) : localMap y 0 = y := by simp [localMap,point_zero]

lemma local_C3 (y : Event) : ContDiff ℝ 3 (localMap y) :=
  (point_C3 y).comp (projectAt y).contDiff

lemma local_mem {y : Event} (hx : y.2.2 ∈ S2) :
    ∀ᶠ p in 𝓝 0, (localMap y p).2.2 ∈ S2 := by
  have he : Tendsto (projectAt y) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (projectAt y).continuous.continuousAt (x := 0)
  filter_upwards [he.eventually (near_disk zero_disk)] with p hp
  exact point_mem hx (Collar.proj_tan hx _) hp.le

lemma local_diff (y p a : Event) :
    fderiv ℝ (localMap y) p a = J y (projectAt y p) (projectAt y a) := by
  rw [localMap,fderiv_comp p ((point_C3 y).differentiable (by norm_num) _)
    ((projectAt y).differentiable _), ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    J_eq]

lemma local_tan {y : Event} (hx : y.2.2 ∈ S2) :
    ∀ᶠ p in 𝓝 0, ∀ a, Tan (localMap y p).2.2 (fderiv ℝ (localMap y) p a) := by
  let F : Param := ⟨localMap y,local_C3 y,local_mem hx⟩
  filter_upwards [F.sphere.eventually_nhds] with p hp
  exact F.near hp

lemma local_center {y a : Event} (ha : Tan y.2.2 a) :
    fderiv ℝ (localMap y) 0 a = a := by
  rw [local_diff,map_zero,project_eq ha,J_zero]

namespace Coordinates

lemma project_first {y a : Event} (ha : Tan y.2.2 a) {f : Event → ℝ} (hf : ContDiff ℝ 2 f) :
    fderiv ℝ (f ∘ projectAt y) 0 a = fderiv ℝ f 0 a := by
  rw [fderiv_comp _ (hf.differentiable (by norm_num) _)
    ((projectAt y).differentiable _),ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,
    map_zero,project_eq ha]

lemma project_second {y a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b)
    {f : Event → ℝ} (hf : ContDiff ℝ 2 f) :
    fderiv ℝ (fderiv ℝ (f ∘ projectAt y)) 0 a b = fderiv ℝ (fderiv ℝ f) 0 a b := by
  have hd : fderiv ℝ (f ∘ projectAt y) =
      fun p => (fderiv ℝ f (projectAt y p)).comp (projectAt y) := by
    funext p
    rw [fderiv_comp _ (hf.differentiable (by norm_num) _)
      ((projectAt y).differentiable _),ContinuousLinearMap.fderiv]
  have hf' := hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have hg := (hf.comp (projectAt y).contDiff).fderiv_right
    (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have h₁ := derivative hg 0 a
  have ht := (projectAt y).hasFDerivAt.comp_hasDerivAt 0 (affine_deriv 0 a)
  have h₂ := (hf'.differentiable one_ne_zero 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht
    (by simp [affine_zero])
  rw [project_eq ha] at h₂
  have h₃ := h₁.unique (((h₂.clm_comp (hasDerivAt_const (0:ℝ) (projectAt y)))).congr_of_eventuallyEq
    (Eventually.of_forall (fun _ => by rw [hd]; rfl)))
  rw [h₃]
  simp [project_eq hb]

end Coordinates

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
