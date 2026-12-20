module

public import NullPenrose.Characteristic.AngularRoot

/-!
# A smooth global clock along the generators

Integrate a positive lapse and invert the resulting triangular map by
the inverse function theorem. A uniform lower bound is needed only for
the extension to the whole coordinate space.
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

lemma inverse_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : WithTop ℕ∞} (hk : k ≠ 0) {f g : E → E}
    (hf : ContDiff ℝ k f) (hi : ∀ z, Injective (fderiv ℝ f z))
    (hl : LeftInverse g f) (hr : RightInverse g f) : ContDiff ℝ k g := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨x,rfl⟩ := hr.surjective y
  let D := fderiv ℝ f x
  let A := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr (hi x)) (LinearMap.range_eq_top.mpr
      (LinearMap.surjective_of_injective (hi x)))
  have hA : HasFDerivAt f (A : E →L[ℝ] E) x := (hf.differentiable hk _).hasFDerivAt
  have hc := hf.contDiffAt.to_localInverse hA hk
  have ht := (hf.contDiffAt.hasStrictFDerivAt hA hk).localInverse_unique
    (g := g) (Eventually.of_forall hl)
  exact hc.congr_of_eventuallyEq ht

structure Lapse where
  speed : Base → ℝ
  d : ℝ
  smooth : ContDiff ℝ 5 speed
  pos : 0 < d
  lower : ∀ z, d ≤ speed z

namespace Lapse

variable (L : Lapse)

def time (z : Base) := ∫ t in (0:ℝ)..z.1, L.speed (t,z.2)
def forward (z : Base) : Base := (L.time z,z.2)

lemma time_C5 : ContDiff ℝ 5 L.time :=
  smooth_radial_integral (T := fun _ => 0) (k := 5) contDiff_const L.smooth

lemma forward_C5 : ContDiff ℝ 5 L.forward := L.time_C5.prodMk contDiff_snd
lemma positive (z : Base) : 0 < L.speed z := L.pos.trans_le (L.lower z)
lemma time_zero (x : V3) : L.time (0,x) = 0 := intervalIntegral.integral_same

lemma time_deriv (x : V3) (s : ℝ) :
    HasDerivAt (fun t => L.time (t,x)) (L.speed (s,x)) s :=
  radial_integral_deriv (T := fun _ => 0) L.smooth.continuous x s

lemma time_strict (x : V3) : StrictMono (fun s => L.time (s,x)) :=
  strictMono_of_deriv_pos (fun s => (L.time_deriv x s).deriv.symm ▸ L.positive _)

lemma time_bound (x : V3) : Monotone (fun s => L.time (s,x) - L.d * s) := by
  have hd (s : ℝ) : HasDerivAt (fun t => L.time (t,x) - L.d * t) (L.speed (s,x) - L.d) s :=
    ((L.time_deriv x s).sub ((hasDerivAt_id' s).const_mul L.d)).congr_deriv
      (by rw [mul_one])
  apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
  intro s
  rw [(hd s).deriv]
  exact sub_nonneg.mpr (L.lower _)

lemma time_onto (x : V3) : Surjective (fun s => L.time (s,x)) := by
  intro r
  let a := min 0 (r/L.d)
  let b := max 0 (r/L.d)
  have ha : a ≤ 0 := min_le_left ..
  have hb : 0 ≤ b := le_max_left ..
  have h₁ := L.time_bound x ha
  have h₂ := L.time_bound x hb
  dsimp only at h₁ h₂
  rw [L.time_zero] at h₁ h₂
  have h₃ : L.d * a ≤ r := (le_div_iff₀' L.pos).mp (min_le_right ..)
  have h₄ : r ≤ L.d * b := (div_le_iff₀' L.pos).mp (le_max_right ..)
  have hf : Continuous (fun t => L.time (t,x)) :=
    L.time_C5.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (ha.trans hb) hf.continuousOn
    (show r ∈ Icc (L.time (a,x)) (L.time (b,x)) from ⟨by linarith, by linarith⟩)
  exact ⟨s,hs⟩

lemma bijective : Bijective L.forward := by
  constructor
  · rintro ⟨s,x⟩ ⟨t,y⟩ h
    have he : x = y := congrArg Prod.snd h
    subst y
    exact Prod.ext ((L.time_strict x).injective (congrArg Prod.fst h)) rfl
  · rintro ⟨s,x⟩
    obtain ⟨t,ht⟩ := L.time_onto x s
    exact ⟨(t,x),Prod.ext ht rfl⟩

lemma time_rate (z : Base) : radial L.time z = L.speed z :=
  (radial_deriv (L.time_C5.differentiable (by norm_num) z)).unique (L.time_deriv z.2 z.1)

lemma nondegenerate (z : Base) : Injective (fderiv ℝ L.forward z) := by
  have hf := (L.time_C5.differentiable (by norm_num) z).hasFDerivAt
  have hd : HasFDerivAt L.forward
      ((fderiv ℝ L.time z).prod (ContinuousLinearMap.snd ℝ ℝ V3)) z :=
    hf.prodMk (hasFDerivAt_snd ..)
  rw [hd.fderiv]
  intro a b h
  have hs' := congrArg Prod.snd h
  have hs : a.2 = b.2 := hs'
  have h0 : fderiv ℝ L.time z (a-b) = 0 := by
    rw [map_sub, sub_eq_zero]; exact congrArg Prod.fst h
  have he : a-b = (a.1-b.1) • ((1,0) : Base) := by
    refine Prod.ext (by simp) ?_
    rw [Prod.snd_sub, hs, sub_self]; simp
  rw [he,map_smul,smul_eq_mul] at h0
  change (a.1-b.1) * radial L.time z = 0 at h0
  rw [L.time_rate] at h0
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (L.positive z).ne')) hs

def backward : Base → Base := (Equiv.ofBijective L.forward L.bijective).symm

lemma back_fwd : LeftInverse L.backward L.forward :=
  (Equiv.ofBijective L.forward L.bijective).symm_apply_apply
lemma fwd_back : RightInverse L.backward L.forward :=
  (Equiv.ofBijective L.forward L.bijective).apply_symm_apply

lemma backward_C5 : ContDiff ℝ 5 L.backward :=
  inverse_smooth (by norm_num) L.forward_C5 L.nondegenerate L.back_fwd L.fwd_back

end Lapse
end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
