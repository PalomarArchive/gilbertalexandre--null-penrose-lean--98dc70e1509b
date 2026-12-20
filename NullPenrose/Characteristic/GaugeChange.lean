module

public import NullPenrose.Characteristic.GaugeLapse

/-!
# Inverting the clock on the physical interval

The inverse speed is positive. Differentiating the inverse recovers its
first and second derivatives, including at the initial and terminal cuts.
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

namespace Affine.Lapse

variable (L : Lapse)

def old (z : Base) := (L.backward z).1
def scale (z : Base) := (L.speed (L.backward z))⁻¹

lemma old_C5 : ContDiff ℝ 5 L.old := L.backward_C5.fst
lemma scale_C5 : ContDiff ℝ 5 L.scale := (L.smooth.comp L.backward_C5).inv
  (fun _ => (L.positive _).ne')

lemma old_eq (z : Base) : L.backward z = (L.old z, z.2) := by
  have he := congrArg Prod.snd (L.fwd_back z)
  exact Prod.ext rfl he

lemma old_time (t : ℝ) (x : V3) : L.old (L.time (t,x),x) = t :=
  congrArg Prod.fst (L.back_fwd (t,x))

lemma time_old (z : Base) : L.time (L.old z,z.2) = z.1 := by
  rw [← L.old_eq]
  exact congrArg Prod.fst (L.fwd_back z)

lemma old_zero (x : V3) : L.old (0,x) = 0 := by
  simpa only [L.time_zero] using L.old_time 0 x

lemma old_strict (x : V3) : StrictMono (fun s => L.old (s,x)) := by
  intro s t hs
  apply (L.time_strict x).lt_iff_lt.mp
  exact (show L.time (L.old (s,x),x) < L.time (L.old (t,x),x) by
    rw [L.time_old (s,x),L.time_old (t,x)]
    exact hs)

lemma old_mem {x : V3} {s t : ℝ} :
    L.old (s,x) ∈ Icc 0 t ↔ s ∈ Icc 0 (L.time (t,x)) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have a := (L.time_strict x).monotone h₁
    have b := (L.time_strict x).monotone h₂
    rw [L.time_zero,L.time_old (s,x)] at a
    rw [L.time_old (s,x)] at b
    exact ⟨a,b⟩
  · rintro ⟨h₁,h₂⟩
    have a := (L.old_strict x).monotone h₁
    have b := (L.old_strict x).monotone h₂
    rw [L.old_zero] at a
    rw [L.old_time] at b
    exact ⟨a,b⟩

lemma scale_pos (z : Base) : 0 < L.scale z := inv_pos.mpr (L.positive _)

lemma old_rate (z : Base) : radial L.old z = L.scale z := by
  rcases z with ⟨s,x⟩
  have h := radial_deriv (L.old_C5.differentiable (by norm_num) (s,x))
  have hc : HasDerivAt (fun t => L.time (L.old (t,x),x))
      (L.speed (L.old (s,x),x) * radial L.old (s,x)) s :=
    (L.time_deriv x (L.old (s,x))).comp_of_eq s h rfl
  have hi : HasDerivAt (fun t => L.time (L.old (t,x),x)) 1 s :=
    (hasDerivAt_id' s).congr_of_eventuallyEq (Eventually.of_forall (fun t => L.time_old (t,x)))
  have he := hc.unique hi
  rw [scale,L.old_eq]
  exact eq_inv_of_mul_eq_one_right he

lemma old_derivative (s : ℝ) (x : V3) :
    HasDerivAt (fun t => L.old (t,x)) (L.scale (s,x)) s :=
  (radial_deriv (L.old_C5.differentiable (by norm_num) (s,x))).congr_deriv (L.old_rate _)

lemma backward_derivative (s : ℝ) (x : V3) :
    HasDerivAt (fun t => L.backward (t,x)) (L.scale (s,x) • ((1,0):Base)) s := by
  have hd := (L.old_derivative s x).prodMk (hasDerivAt_const s x)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => L.old_eq (t,x))).congr_deriv
    (by simp)

lemma radial_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Base → F} (hf : ContDiff ℝ 1 f) (z : Base) :
    radial (f ∘ L.backward) z = L.scale z • radial f (L.backward z) := by
  rcases z with ⟨s,x⟩
  have h := (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
    (L.backward_derivative s x)
  exact (radial_deriv ((hf.comp (L.backward_C5.of_le (by norm_num))).differentiable
    one_ne_zero (s,x))).unique (h.congr_deriv (by rw [map_smul]; rfl))

lemma scale_rate (z : Base) : radial L.scale z = - radial L.speed (L.backward z) * L.scale z ^ 3 := by
  rcases z with ⟨s,x⟩
  have hf := L.smooth.comp L.backward_C5
  have h := (radial_deriv (hf.differentiable (by norm_num) (s,x))).inv
    (L.positive (L.backward (s,x))).ne'
  have he := (radial_deriv (L.scale_C5.differentiable (by norm_num) (s,x))).unique h
  rw [he,L.radial_comp (L.smooth.of_le (by norm_num)),smul_eq_mul,Function.comp_apply,
    scale,div_eq_mul_inv,← inv_pow]
  ring

end Affine.Lapse

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
