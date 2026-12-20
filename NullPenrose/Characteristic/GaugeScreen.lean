module

public import NullPenrose.Characteristic.GaugeClock

/-!
# Terminal normalization of the angular metric

Before normalization assume only a positive terminal expansion and a
round representative of the terminal two-metric. No radial normalization
is part of this input. The affine change of parameter gives both the
new terminal graph and its prescribed expansion.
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

structure ScreenData where
  T : V3 → ℝ
  R : V3 → ℝ
  q : Base → Endo
  κ : Base → ℝ
  cut : ContDiff ℝ 5 T
  size : ContDiff ℝ 5 R
  smooth : ContDiff ℝ 5 q
  rateSmooth : ContDiff ℝ 5 (radial q)
  inaffinity : ContDiff ℝ 5 κ
  hT : ∀ x ∈ S2, 0 < T x
  hR : ∀ x ∈ S2, 0 < R x
  symmetric : ∀ ω, ∀ s ∈ Icc 0 (T (nVec ω.1 ω.2)), (skyBlock q ω s)ᵀ = skyBlock q ω s
  det_pos : ∀ ω, ∀ s ∈ Icc 0 (T (nVec ω.1 ω.2)), 0 < (skyBlock q ω s).det
  tr_pos : ∀ ω, ∀ s ∈ Icc 0 (T (nVec ω.1 ω.2)), 0 < Matrix.trace (skyBlock q ω s)
  graph : ∀ ω, skyBlock q ω (T (nVec ω.1 ω.2)) = R (nVec ω.1 ω.2)^2 • (1 : M2)
  expanding : ∀ ω, 0 < Matrix.trace (skyBlock (radial q) ω (T (nVec ω.1 ω.2)))

namespace ScreenData

variable (A : ScreenData)

lemma radius_exists : ∃ r : V3 → ℝ, ContDiff ℝ 5 r ∧ (∀ x, 0 < r x) ∧
    ∀ x ∈ S2, r x = A.R x := by
  obtain ⟨r,hr,hp,he⟩ := positive_near isCompact_S2 ⟨_,nVec_dot_self 0 0⟩ A.size A.hR
  exact ⟨r,hr,hp,fun x hx => (he x hx).self_of_nhds⟩

def slope (x : V3) := Screen.tr x (radial A.q (A.T x,x)) / (4 * A.radius_exists.choose x)

lemma slope_C5 : ContDiff ℝ 5 A.slope :=
  (Screen.tr_smooth contDiff_id (A.rateSmooth.comp (A.cut.prodMk contDiff_id))).div
    (contDiff_const.mul A.radius_exists.choose_spec.1)
    (fun x => (mul_pos (by norm_num) (A.radius_exists.choose_spec.2.1 x)).ne')

lemma slope_eq (ω : ℝ × ℝ) :
    A.slope (nVec ω.1 ω.2) =
      Matrix.trace (skyBlock (radial A.q) ω (A.T (nVec ω.1 ω.2))) / (4*A.R (nVec ω.1 ω.2)) := by
  rw [slope,A.radius_exists.choose_spec.2.2 _ (nVec_dot_self _ _),tr_block (axes_frame ω)]
  rfl

lemma slope_pos (x : V3) (hx : x ∈ S2) : 0 < A.slope x := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [A.slope_eq (θ,φ)]
  exact div_pos (A.expanding _) (mul_pos (by norm_num) (A.hR _ hx))

def clock : Clock where
  T := A.T
  slope := A.slope
  κ := A.κ
  cut := A.cut
  endRate := A.slope_C5
  inaffinity := A.inaffinity
  hT := A.hT
  pos := A.slope_pos

def pull := A.q ∘ A.clock.lapse.backward

lemma pull_C5 : ContDiff ℝ 5 A.pull := A.smooth.comp A.clock.lapse.backward_C5

lemma pull_block (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock A.pull ω s = skyBlock A.q ω (A.clock.lapse.old (s,nVec ω.1 ω.2)) := by
  rw [skyBlock,pull,Function.comp_apply,A.clock.lapse.old_eq]
  rfl

lemma pull_rate (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock (radial A.pull) ω s = A.clock.lapse.scale (s,nVec ω.1 ω.2) •
      skyBlock (radial A.q) ω (A.clock.lapse.old (s,nVec ω.1 ω.2)) := by
  rw [skyBlock,pull,A.clock.lapse.radial_comp (A.smooth.of_le (by norm_num)),
    block_smul,A.clock.lapse.old_eq]
  rfl

lemma normalized (ω : ℝ × ℝ) :
    Matrix.trace (skyBlock (radial A.pull) ω (A.clock.finish (nVec ω.1 ω.2))) =
      4 * A.R (nVec ω.1 ω.2) := by
  let x := nVec ω.1 ω.2
  have hx : x ∈ S2 := nVec_dot_self _ _
  have ht : A.clock.lapse.old (A.clock.finish x,x) = A.T x := A.clock.lapse.old_time _ _
  have hs : A.clock.lapse.scale (A.clock.finish x,x) = (A.slope x)⁻¹ :=
    A.clock.final_scale hx
  rw [A.pull_rate, ht, hs, Matrix.trace_smul, smul_eq_mul, A.slope_eq ω]
  have hr := A.hR x hx
  have he := A.expanding ω
  dsimp only [x] at hr ⊢
  field_simp

def screen : ScreenMetric where
  T := A.clock.finish
  R := A.R
  q := A.pull
  time := A.clock.finish_C5.of_le (by norm_num)
  size := A.size.of_le (by norm_num)
  smooth := A.pull_C5.of_le (by norm_num)
  hT _ := A.clock.finish_pos
  hR := A.hR
  symmetric ω s hs := by rw [A.pull_block]; exact A.symmetric _ _ (A.clock.lapse.old_mem.mpr hs)
  det_pos ω s hs := by rw [A.pull_block]; exact A.det_pos _ _ (A.clock.lapse.old_mem.mpr hs)
  tr_pos ω s hs := by rw [A.pull_block]; exact A.tr_pos _ _ (A.clock.lapse.old_mem.mpr hs)
  graph ω := by
    rw [skyBlock,pull,Function.comp_apply,A.clock.final]
    exact A.graph ω
  normalized := A.normalized

theorem initial (x : V3) : A.screen.q (0,x) = A.q (0,x) := by
  change A.q (A.clock.lapse.backward (0,x)) = _
  rw [A.clock.initial]

theorem terminal (x : V3) :
    A.screen.q (A.screen.T x,x) = A.q (A.T x,x) := by
  change A.q (A.clock.lapse.backward (A.clock.finish x,x)) = _
  rw [A.clock.final]
  rfl

theorem affine {z : Base} (hz : z ∈ tube A.screen.T) :
    radial (radial A.clock.lapse.old) z +
      A.κ (A.clock.lapse.backward z) * radial A.clock.lapse.old z ^ 2 = 0 := by
  rw [A.clock.second hz,neg_mul]
  exact neg_add_cancel _

end ScreenData

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
