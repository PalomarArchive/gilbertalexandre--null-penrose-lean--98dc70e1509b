module

public import NullPenrose.Uniformization.BondiScaledOrder

/-!
# The canonical boosted affine gauge

Use the actual nonaffinity at the tilted luminosity radius, divided by
the boost factor. Its integrated lapse determines the affine levels
with the correct initial graph and normalization at infinity. Four
differentiated orders supply the regularity for the chart curvature.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

structure Cut where
  radius : V3 → ℝ
  positive : ∀ x, 0 < radius x
  smooth : ContDiff ℝ 4 radius

namespace Cut
variable (C : Cut) (O : Observer) (S : Expansion)

def origin (y : V3) := O.f y * C.radius y

def coefficient (z : Base3) := (O.f z.2)⁻¹ * S.κ (change O z)

variable {S} (h : ScaledOrder 3 4 S.κ)

def gauge (h : ScaledOrder 3 4 S.κ) : Gauge where
  origin := C.origin O
  positive y := mul_pos (O.fpos y) (C.positive y)
  smooth := (O.f_C2.mul (C.smooth.of_le (by norm_num)))
  κ := coefficient O S
  order := ((h.divided O).of_le (by decide : 2 ≤ 4)).second

lemma calibrated : (C.gauge O h).Calibrated O S := by
  intro y _ t _
  change (O.f y)⁻¹ * _ = _
  rw [div_eq_mul_inv, mul_comm]
  rfl

lemma initial (y : V3) : (C.gauge O h).tilted O 0 y = C.radius y := by
  rw [Gauge.tilted,level,Gauge.R,Bundle.sectionRadius,Ray.radius_zero]
  exact mul_div_cancel_left₀ _ (O.fpos y).ne'

lemma remaining :
    Order 1 4 (C.gauge O h).remaining := by
  exact (((h.divided O).integrate (by decide : 0 < 2)).delta).integrate (by decide : 0 < 1)

lemma chart : ContDiff ℝ 4 (C.gauge O h).chart := by
  have hr : ContDiff ℝ 4 (C.gauge O h).remaining := by simpa using (C.remaining O h).smooth
  have hi : ContDiff ℝ 4 (C.gauge O h).origin :=
    (boost_smooth (k := 4) O).mul C.smooth
  have hu : ContDiff ℝ 4 (C.gauge O h).intercept :=
    hi.add (hr.comp (hi.prodMk contDiff_id))
  exact ((contDiff_fst.sub (hu.comp contDiff_snd)).add hr).prodMk contDiff_snd

theorem levels {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ 4 ((C.gauge O h).R s) := by
  let D := C.gauge O h
  rw [contDiff_iff_contDiffAt]
  intro x
  let z := (D.R s x,x)
  have hd : HasFDerivAt D.chart (D.linearization z : Base3 →L[ℝ] Base3) z :=
    (D.chart_smooth.differentiable (by norm_num) _).hasFDerivAt
  have hL : ∃ g : Base3 → Base3, ContDiffAt ℝ 4 g (D.chart z) ∧
      ∀ᶠ y in 𝓝 (D.chart z), D.chart (g y) = y := by
    have hc := (C.chart O h).contDiffAt (x := z)
    exact ⟨_, hc.to_localInverse hd (by norm_num),
      (hc.hasStrictFDerivAt hd (by norm_num)).eventually_right_inverse⟩
  obtain ⟨g,hg,he⟩ := hL
  have hz : D.chart z = (s,x) := D.chart_radius hs x
  rw [hz] at hg he
  have hi : ContDiff ℝ 4 (fun y : V3 => (s,y)) := contDiff_const.prodMk contDiff_id
  refine ((hg.comp (f := fun y => (s,y)) x hi.contDiffAt).fst).congr_of_eventuallyEq ?_
  filter_upwards [(hi.continuous.tendsto x).eventually he] with y hy
  exact congrArg Prod.fst (D.chart_injective ((D.chart_radius hs y).trans hy.symm))

lemma covers {a : ℝ} (ha : ∀ x : Sph, a < C.radius (pt x)) :
    SkyFamily.Covers (C.gauge O h) O a :=
  fun x => (C.initial O h _).symm ▸ ha x

end Cut

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
