module

public import NullPenrose.Uniformization.FGMaxwellSurplus


/-!
# Optical rigidity from vanishing volume loss

The area comparison gives a common root mean square intercept, with no
assumed relation between area and the extremal radius. At any fixed
positive level the normalized affine scales stay away from zero and the
terminal tangent line recovers the radius in the limit. Two such levels
give an affine profile. The initial metric then fixes its slope and
intercept.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace BoundaryMaxwell

open RN (rms rms_pos)
variable {Y : ℕ → Physical} {x : Sph} {a : ℝ}

def subseq (C : Clock Y) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) : Clock (Y ∘ k) where
  v := C.v
  continuous := C.continuous
  normalized := C.normalized
  label := C.label ∘ k
  aligned x := (C.aligned x).comp hk
  jac := C.jac ∘ k
  positive n := C.positive (k n)
  measure_limit x := (C.measure_limit x).comp hk
  scale := C.scale ∘ k
  expanding n := C.expanding (k n)
  area n := C.area (k n)

lemma squeeze_square {u v : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : Tendsto v atTop (𝓝 0)) (hu : ∀ᶠ n in atTop, c * u n ^ 2 ≤ v n) :
    Tendsto u atTop (𝓝 0) := by
  have hs := (hv.div_const c).sqrt
  rw [zero_div,Real.sqrt_zero] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun n => norm_nonneg _) ?_
  filter_upwards [hu] with n hn
  rw [sub_zero,Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le hn))

/-- Information on a ray whose integrated volume loss tends to zero. -/
structure Along (C : Clock Y) (a : ℝ) (x : Sph) : Prop where
  positive : 0 < a
  area : ∀ n, (Y n).aC = a
  escaping : Tendsto (fun n => C.stop n x) atTop atTop
  large : ∀ M : ℝ, ∃ s > 0, M < C.v x s
  bounded : ∃ M : ℝ, ∀ᶠ n in atTop, rms (Y n) ≤ M
  small : Tendsto (fun n => loss (Y n) x) atTop (𝓝 0)

namespace Along

variable {C : Clock Y} (h : Along C a x)

include h

lemma variance :
    Tendsto (fun n => intercept (Y n) x - rms (Y n)) atTop (𝓝 0) := by
  apply squeeze_square h.positive h.small
  exact Eventually.of_forall fun n => by
    simpa only [h.area n] using variance_control (Y n) x

lemma intercept_bounded : ∃ M : ℝ, ∀ᶠ n in atTop, intercept (Y n) x ≤ M := by
  obtain ⟨M,hM⟩ := h.bounded
  refine ⟨M+1,?_⟩
  filter_upwards [hM,h.variance.eventually (ge_mem_nhds zero_lt_one)] with n h₁ h₂
  linarith


lemma sampled {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ray (Y n) x (C.scale n x * t)) atTop (𝓝 (C.v x t)) :=
  C.sampled_limit tendsto_id h.escaping ht

/-- The finite affine scales cannot collapse. Otherwise every fixed
positive level would lie below a common bound on the intercept. -/
lemma noncollapse : ∃ c > (0:ℝ), ∀ᶠ n in atTop, c ≤ C.scale n x := by
  obtain ⟨M,hM⟩ := h.intercept_bounded
  obtain ⟨t,ht,hl⟩ := h.large (M+1)
  refine ⟨1/t,by positivity,?_⟩
  filter_upwards [hM,h.escaping.eventually (eventually_ge_atTop t),
    (h.sampled ht.le).eventually (le_mem_nhds hl)] with n hm hn hv
  have hp := residual_nonnegative _ _ (C.at_time n x ⟨ht.le,hn⟩)
  unfold residual at hp
  rw [div_le_iff₀ ht]
  linarith

lemma residual_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => residual (Y n) x (C.scale n x * t)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hc'⟩ := h.noncollapse
  apply squeeze_square (mul_pos hc ht) h.small
  filter_upwards [hc',h.escaping.eventually (eventually_ge_atTop t)] with n hn hs
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn ht.le)
    (sq_nonneg _)).trans (delay_control _ _ (C.at_time n x ⟨ht.le,hs⟩))

lemma limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => C.scale n x * t + intercept (Y n) x) atTop (𝓝 (C.v x t)) := by
  have he := (h.residual_limit ht).add (h.sampled ht.le)
  simpa only [residual,sub_add_cancel,zero_add] using he

lemma scale_limit :
    Tendsto (fun n => C.scale n x) atTop (𝓝 (C.v x 2 - C.v x 1)) := by
  refine ((h.limit (by norm_num : (0:ℝ) < 2)).sub (h.limit zero_lt_one)).congr fun n => ?_
  ring

lemma intercept_limit :
    Tendsto (fun n => intercept (Y n) x) atTop (𝓝 (C.v x 1 - (C.v x 2 - C.v x 1))) := by
  refine ((h.limit zero_lt_one).sub h.scale_limit).congr fun n => ?_
  ring

lemma profile (t : ℝ) (ht : 0 ≤ t) :
    C.v x t = (C.v x 2 - C.v x 1)*t + (C.v x 1 - (C.v x 2 - C.v x 1)) := by
  have he : ∀ s ∈ Ioi (0:ℝ), C.v x s = (C.v x 2 - C.v x 1)*s +
      (C.v x 1 - (C.v x 2 - C.v x 1)) := fun s hs =>
    tendsto_nhds_unique (h.limit hs) ((h.scale_limit.mul_const s).add h.intercept_limit)
  have hc : IsClosed {s | C.v x s = (C.v x 2 - C.v x 1)*s +
      (C.v x 1 - (C.v x 2 - C.v x 1))} :=
    isClosed_eq (C.continuous.uncurry_left x)
      ((continuous_const.mul continuous_id').add continuous_const)
  exact closure_minimal (s := Ioi (0:ℝ)) (fun _ hs => he _ hs) hc (by rw [closure_Ioi]; exact ht)

lemma affine (t : ℝ) (ht : 0 ≤ t) : C.v x t = C.v x 0 + t := by
  have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul (C.v x 2 - C.v x 1)).add_const
    (C.v x 1 - (C.v x 2 - C.v x 1))).hasDerivWithinAt (s := Ici 0)).congr
      h.profile (h.profile 0 le_rfl)
  have hv := ((C.normalized x).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hd.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [mul_one] at hv
  rw [h.profile t ht,h.profile 0 le_rfl,← hv]
  ring

lemma rms_limit : Tendsto (fun n => rms (Y n)) atTop (𝓝 (C.v x 0)) := by
  have he := h.intercept_limit.sub h.variance
  simpa only [sub_sub_cancel,sub_zero,h.affine 1 zero_le_one,h.affine 2 (by norm_num : (0:ℝ) ≤ 2),
    add_sub_add_left_eq_sub,show (2:ℝ)-1=1 by norm_num,add_sub_cancel_right] using he

end Along
theorem affine (C : Clock Y) (ha : 0 < a)
    (ha₀ : Real.sqrt (∫ x, C.v x 0 ^ 2 ∂skyMeasure) = a)
    (hs : ∀ n, (Y n).aC = a)
    (hcap : ∀ x, Tendsto (fun n => time (Y n) x + intercept (Y n) x) atTop atTop)
    (hu : ∀ x, ∀ M : ℝ, ∃ s > 0, M < C.v x s)
    (hb : ∃ M : ℝ, ∀ᶠ n in atTop, rms (Y n) ≤ M)
    (hl : Tendsto (fun n => RN.surplus (Y n)) atTop (𝓝 0)) :
    C.Affine a := by
  obtain ⟨k,hk,hg⟩ := loss_subsequence hl
  obtain ⟨M,hM⟩ := hb
  let J := subseq C hk.tendsto_atTop
  have he : ∀ᵐ x ∂skyMeasure, Along J a x := by
    filter_upwards [hg] with x hx
    exact ⟨ha,fun _ => hs _,(C.stop_limit (hcap x)).comp hk.tendsto_atTop,
      hu x,⟨M,hk.tendsto_atTop.eventually hM⟩,hx⟩
  obtain ⟨x,hx⟩ := he.exists
  have hp : a ≤ C.v x 0 := ge_of_tendsto hx.rms_limit
    (Eventually.of_forall fun n => (hs (k n)).symm.trans_le (RN.area_le_rms _))
  let _ := round_sky_full_support
  have hi : ∀ y, C.v y 0 = C.v x 0 := by
    have h : (fun y => C.v y 0) =ᵐ[skyMeasure] (fun _ => C.v x 0) := by
      filter_upwards [he] with y hy
      exact tendsto_nhds_unique hy.rms_limit hx.rms_limit
    exact congrFun (Measure.eq_of_ae_eq h (C.continuous.uncurry_right 0) continuous_const)
  have ht : C.v x 0 = a := by
    have hf : (fun y => C.v y 0 ^ 2) = fun _ => C.v x 0 ^ 2 := funext fun y => by rw [hi y]
    rw [hf,integral_const,probReal_univ,one_smul,Real.sqrt_sq (ha.le.trans hp)] at ha₀
    exact ha₀
  intro y t ht'
  have he' : (fun x => C.v x t) =ᵐ[skyMeasure] (fun _ => a + t) := by
    filter_upwards [he] with z hz
    exact (hz.affine t ht').trans (congrArg (· + t) ((hi z).trans ht))
  exact congrFun (Measure.eq_of_ae_eq he' (C.continuous.uncurry_right t) continuous_const) y

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
