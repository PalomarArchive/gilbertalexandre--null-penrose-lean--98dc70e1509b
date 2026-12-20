module

public import NullPenrose.Characteristic.ImmersionCurvature

/-!
# Pullback of the spacetime metric in product coordinates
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

structure Map4 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : Event → E
  smooth : ContDiff ℝ 7 f

namespace Map4

variable (P : Map4 E)

def D := fderiv ℝ P.f

def push (y : Event) := (P.D y).comp (projectAt y)

lemma push_eq {y a : Event} (ha : Tan y.2.2 a) : P.push y a = P.D y a := by
  rw [push,ContinuousLinearMap.comp_apply,project_eq ha]

lemma D_C6 : ContDiff ℝ 6 P.D := P.smooth.fderiv_right (by norm_num)

lemma push_C6 (a : Event) : ContDiff ℝ 6 (fun y => P.push y a) :=
  P.D_C6.clm_apply (contDiff_const.prodMk
    (contDiff_const.prodMk (contDiff_tproj (contDiff_snd.comp contDiff_snd) contDiff_const)))

def formAt (M : Ambient E) (y : Event) : Form :=
  form (fun a b => M.g (P.f y) (P.push y a) (P.push y b))
    (fun _ _ => M.symm ..) (by intros; simp)
    (by intros; simp)

lemma form_C2 (M : Ambient E) : ContDiff ℝ 2 (P.formAt M) := by
  apply contDiff_clm_apply_iff.mpr
  intro a
  apply contDiff_clm_apply_iff.mpr
  intro b
  exact ((M.smooth.comp (P.smooth.of_le (by norm_num))).clm_apply
    ((P.push_C6 a).of_le (by norm_num))).clm_apply ((P.push_C6 b).of_le (by norm_num))

def pullback (M : Ambient E) : Raw where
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

lemma pullback_C6 (M : Ambient E) : ContDiff ℝ 6 (P.pullback M).g := by
  apply contDiff_clm_apply_iff.mpr
  intro a
  apply contDiff_clm_apply_iff.mpr
  intro b
  exact ((M.regular.comp (P.smooth.of_le (by norm_num))).clm_apply (P.push_C6 a)).clm_apply (P.push_C6 b)

lemma metric (M : Ambient E) {y a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :
    (P.pullback M).g y a b = M.g (P.f y) (P.D y a) (P.D y b) := by
  change M.g (P.f y) (P.push y a) (P.push y b) = _
  rw [P.push_eq ha,P.push_eq hb]

variable (M : Ambient E)

def frame (y u v : Event) : Basis4 E := ⟨P.D y ell,P.D y other,P.D y u,P.D y v⟩

lemma valid {y u v : Event} (h : (Tetrad.standard u v).Valid (P.pullback M) y) :
    (P.frame y u v).Valid M (P.f y) := by
  have hl : Tan y.2.2 ell := h.hl
  have hn : Tan y.2.2 other := h.hn
  have hu : Tan y.2.2 u := h.hu
  have hv : Tan y.2.2 v := h.hv
  exact ⟨
    (P.metric M hl hl).symm.trans h.ll,(P.metric M hl hn).symm.trans h.ln,
    (P.metric M hl hu).symm.trans h.lu,(P.metric M hl hv).symm.trans h.lv,
    (P.metric M hn hn).symm.trans h.nn,(P.metric M hn hu).symm.trans h.nu,
    (P.metric M hn hv).symm.trans h.nv,(P.metric M hu hu).symm.trans h.uu,
    (P.metric M hu hv).symm.trans h.uv,(P.metric M hv hv).symm.trans h.vv⟩

end Map4

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
