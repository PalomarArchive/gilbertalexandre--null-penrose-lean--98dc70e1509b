module

public import NullPenrose.Characteristic.GaugeInverse

/-!
# Pulling back the characteristic surface

The original null frame need not be affine. The angular coordinates
may differ by an arbitrary smooth relabeling of the final sky. The
four-dimensional metric supplies both the induced screen metric and
the acceleration coefficient.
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

lemma sphere_deriv {x v : V3} (hx : x ∈ S2) (hv : v ⬝ᵥ x = 0) :
    ∃ f : ℝ → V3, f 0 = x ∧ HasDerivAt f v 0 ∧ ∀ᶠ t in 𝓝 0, f t ∈ S2 := by
  obtain ⟨f,hf,hd,hs⟩ := Collar.sphere_curve hx hv
  exact ⟨f,hf,hd,Eventually.of_forall hs⟩

lemma map_tangent {φ : V3 → V3} (hφ : ContDiff ℝ 1 φ)
    (hm : MapsTo φ S2 S2) {x v : V3} (hx : x ∈ S2) (hv : v ⬝ᵥ x = 0) :
    fderiv ℝ φ x v ⬝ᵥ φ x = 0 := by
  obtain ⟨f,hf,hd,hs⟩ := sphere_deriv hx hv
  have hh := (hφ.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd hf.symm
  have he : (fun t => (φ (f t)) ⬝ᵥ (φ (f t))) =ᶠ[𝓝 0] fun _ => (1:ℝ) :=
    hs.mono fun t h => hm h
  have hn := (hasDerivAt_dot hh hh).unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq he)
  rw [Function.comp_apply,hf,dotProduct_comm (φ x)] at hn
  linarith only [hn]

structure Input where
  M : Raw
  endTime : V3 → ℝ
  φ : V3 → V3
  A : ScreenData
  regular : ContDiff ℝ 5 M.g
  frame : M.HorizonFrame endTime
  label : ContDiff ℝ 5 φ
  sky : MapsTo φ S2 S2
  cut : ∀ x ∈ S2, A.T x = endTime (φ x)
  accel : ∀ z ∈ tube A.T, A.κ z = M.inaffinity (z.1,φ z.2)
  metric : ∀ z ∈ tube A.T, ∀ u v : V3, u ⬝ᵥ z.2 = 0 → v ⬝ᵥ z.2 = 0 →
    M.g (atH (z.1,φ z.2)) (horizontal (fderiv ℝ φ z.2 u))
      (horizontal (fderiv ℝ φ z.2 v)) = A.q z v ⬝ᵥ u

namespace Input

variable (I : Input)

def α := I.A.clock.lapse.scale
def τ := I.A.clock.lapse.old
def ψ := fderiv ℝ I.φ
def oldBase (z : Base) : Base := (I.τ z, I.φ z.2)
def center (z : Base) : Event := atH (I.oldBase z)

lemma α_C5 : ContDiff ℝ 5 I.α := I.A.clock.lapse.scale_C5
lemma α_pos (z : Base) : 0 < I.α z := I.A.clock.lapse.scale_pos z
lemma τ_C5 : ContDiff ℝ 5 I.τ := I.A.clock.lapse.old_C5
lemma τ_rate (z : Base) : radial I.τ z = I.α z := I.A.clock.lapse.old_rate z
lemma ψ_C4 : ContDiff ℝ 4 I.ψ := I.label.fderiv_right (by norm_num)
lemma center_C5 : ContDiff ℝ 5 I.center :=
  atH_smooth.comp (I.τ_C5.prodMk (I.label.comp contDiff_snd))

lemma ψ_tan {x v : V3} (hx : x ∈ S2) (hv : v ⬝ᵥ x = 0) :
    I.ψ x v ⬝ᵥ I.φ x = 0 := map_tangent (I.label.of_le (by norm_num)) I.sky hx hv

variable {I} {z : Base} (hz : z ∈ tube I.A.screen.T)
include hz

lemma clock_mem : (I.τ z,z.2) ∈ tube I.A.T :=
  ⟨hz.1,I.A.clock.lapse.old_mem.mpr hz.2⟩

lemma old_mem : I.oldBase z ∈ tube I.endTime :=
  ⟨I.sky hz.1, by rw [oldBase,← I.cut _ hz.1]; exact (clock_mem hz).2⟩

lemma split : I.M.Split (I.center z) := I.frame.basis _ (old_mem hz)

lemma accel_eq :
    I.M.inaffinity (I.oldBase z) * I.α z ^ 2 + radial I.α z = 0 := by
  have h := I.A.clock.affine hz
  rw [I.A.clock.lapse.old_eq] at h
  change radial I.α z + I.A.κ (I.τ z,z.2) * I.α z ^ 2 = 0 at h
  rw [I.accel _ (clock_mem hz),add_comm] at h
  exact h

lemma screen_eq {u v : V3} (hu : u ⬝ᵥ z.2 = 0) (hv : v ⬝ᵥ z.2 = 0) :
    I.M.g (I.center z) (horizontal (I.ψ z.2 u)) (horizontal (I.ψ z.2 v)) =
      I.A.screen.q z v ⬝ᵥ u := by
  change _ = I.A.q (I.A.clock.lapse.backward z) v ⬝ᵥ u
  rw [I.A.clock.lapse.old_eq]
  exact I.metric _ (clock_mem hz) _ _ hu hv

end Input

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
