module

public import NullPenrose.Characteristic.CoordinateChart

/-!
# Pullback of a spacetime metric

On the sphere the pullback differentiates the actual coordinate map.
The ambient form first projects both tangent vectors, so the angular
radial kernel is retained under arbitrary smooth extensions.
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

structure Change where
  f : Event → Event
  smooth : ContDiff ℝ 4 f

namespace Change

variable (P : Change)

def D := fderiv ℝ P.f

def push (y : Event) := (P.D y).comp (projectAt y)

lemma push_eq {y a : Event} (ha : Tan y.2.2 a) : P.push y a = P.D y a := by
  rw [push,ContinuousLinearMap.comp_apply,project_eq ha]

lemma D_C3 : ContDiff ℝ 3 P.D := P.smooth.fderiv_right (by norm_num)

lemma push_C3 (a : Event) : ContDiff ℝ 3 (fun y => P.push y a) :=
  P.D_C3.clm_apply ((project_C4 a).of_le (by norm_num))

def formAt (M : Raw) (y : Event) : Form :=
  form (fun a b => M.g (P.f y) (P.push y a) (P.push y b))
    (fun _ _ => M.symm ..) (by intros; simp)
    (by intros; simp)

lemma form_C2 (M : Raw) : ContDiff ℝ 2 (P.formAt M) := by
  apply contDiff_clm_apply_iff.mpr
  intro a
  apply contDiff_clm_apply_iff.mpr
  intro b
  exact ((M.smooth.comp (P.smooth.of_le (by norm_num))).clm_apply
    ((P.push_C3 a).of_le (by norm_num))).clm_apply ((P.push_C3 b).of_le (by norm_num))

def pullback (M : Raw) : Raw where
  g := P.formAt M
  smooth := P.form_C2 M
  symm := fun _ _ _ => M.symm ..
  normal y hx b := by
    have he : projectAt y (horizontal y.2.2) = 0 := by
      change proj y.2.2 (horizontal y.2.2) = _
      simp [proj,horizontal,tproj,show y.2.2 ⬝ᵥ y.2.2 = 1 from hx]
    change M.g _ (P.D y (projectAt y (horizontal y.2.2))) (P.push y b) = _
    rw [he,map_zero,map_zero]
    rfl

lemma pullback_C3 {M : Raw} (h : ContDiff ℝ 3 M.g) : ContDiff ℝ 3 (P.pullback M).g := by
  apply contDiff_clm_apply_iff.mpr
  intro a
  apply contDiff_clm_apply_iff.mpr
  intro b
  exact ((h.comp (P.smooth.of_le (by norm_num))).clm_apply (P.push_C3 a)).clm_apply (P.push_C3 b)

lemma metric (M : Raw) {y a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :
    (P.pullback M).g y a b = M.g (P.f y) (P.D y a) (P.D y b) := by
  change M.g (P.f y) (P.push y a) (P.push y b) = _
  rw [P.push_eq ha,P.push_eq hb]

structure At (y : Event) : Prop where
  hx : y.2.2 ∈ S2
  angular : ∀ᶠ p in 𝓝 y, p.2.2 ∈ S2 → (P.f p).2.2 ∈ S2

namespace At

variable {P} {y : Event} (H : P.At y)

def chart : Param where
  f := P.f ∘ localMap y
  smooth := (P.smooth.of_le (by norm_num)).comp (local_C3 y)
  sphere := by
    have ht : Tendsto (localMap y) (𝓝 0) (𝓝 y) := by
      simpa [ContinuousAt,local_zero] using (local_C3 y).continuous.continuousAt (x := 0)
    filter_upwards [local_mem H.hx,ht.eventually H.angular] with p hp h
    exact h hp

lemma center : H.chart.y = P.f y := by
  change P.f (localMap y 0) = _
  rw [local_zero]

lemma diff (p a : Event) : H.chart.D p a =
    P.D (localMap y p) (fderiv ℝ (localMap y) p a) := by
  exact congrArg (fun f : Event →L[ℝ] Event => f a)
    (fderiv_comp p (P.smooth.differentiable (by norm_num) _) ((local_C3 y).differentiable
      (by norm_num) _))

lemma linear {a : Event} (ha : Tan y.2.2 a) : H.chart.L a = P.D y a := by
  rw [Param.L,H.diff,local_center ha,local_zero]

include H in
lemma tangent {a : Event} (ha : Tan y.2.2 a) : Tan (P.f y).2.2 (P.D y a) := by
  have ht := H.chart.tan a
  rwa [H.linear ha,H.center] at ht

variable (M : Raw)

lemma coordinates {a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :
    H.chart.metric M a b =ᶠ[𝓝 0] (P.pullback M).pull y a b ∘ (projectAt y) := by
  filter_upwards [local_tan H.hx] with p hp
  have he (c : Event) (hc : Tan y.2.2 c) :
      fderiv ℝ (localMap y) p c = Normal.J y (projectAt y p) c := by
    rw [local_diff,project_eq hc]
  have hm := P.metric M (hp a) (hp b)
  rw [Param.metric,H.diff,H.diff,show H.chart.f p = P.f (localMap y p) from rfl,← hm,he _ ha,he _ hb]
  rfl

lemma first {a b c : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) :
    Coordinates.d (H.chart.metric M) a b c =
      Coordinates.d ((P.pullback M).pull y) a b c := by
  rw [Coordinates.d,Coordinates.d,(H.coordinates M hb hc).fderiv_eq,
    Coordinates.project_first ha ((P.pullback M).pull_C2 y b c)]

lemma second {a b c e : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c)
    (he : Tan y.2.2 e) :
    Coordinates.dd (H.chart.metric M) a b c e =
      Coordinates.dd ((P.pullback M).pull y) a b c e := by
  have hd := (H.coordinates M hc he).fderiv (𝕜 := ℝ)
  rw [Coordinates.dd,Coordinates.dd,hd.fderiv_eq,
    Coordinates.project_second ha hb ((P.pullback M).pull_C2 y c e)]

lemma lower {a b c : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) :
    Coordinates.lower (H.chart.metric M) a b c =
      (P.pullback M).K y a b c := by
  rw [← (P.pullback M).lower_eq H.hx a b c, Coordinates.lower,Coordinates.lower,
    H.first M ha hb hc,H.first M hb ha hc,H.first M hc ha hb]

theorem koszul {a b c : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) :
    (P.pullback M).K y a b c =
      M.K (P.f y) (P.D y a) (P.D y b) (P.D y c) +
      M.g (P.f y) (H.chart.H 0 a b) (P.D y c) := by
  rw [← H.lower M ha hb hc,H.chart.lower,H.center,H.linear ha,H.linear hb,H.linear hc]

end At

end Change

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
