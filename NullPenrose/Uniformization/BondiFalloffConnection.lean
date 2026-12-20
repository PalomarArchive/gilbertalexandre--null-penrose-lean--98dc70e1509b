module

public import NullPenrose.Uniformization.BondiFalloffCurrent

/-!
# Uniform leading coefficient of the normal connection

The mixed equation has a logarithmic remainder after multiplication
by the square of the radius. A square-root barrier gives a uniform
power estimate suitable for interpolation in the angular variables.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

namespace Falloff

open Real

variable {R C r : ℝ} {f g : ℝ → ℝ}

lemma barrier (hR : 1 ≤ R) (hc : 0 ≤ C) (hr : R ≤ r)
    (hf : ∀ t ≥ R, HasDerivAt f (g t) t) (hg : ∀ t ≥ R, t * g t ≤ C) :
    f r ≤ f R + 2*C*√r := by
  have hd (t : ℝ) (ht : R ≤ t) : HasDerivAt (fun x => 2*C*√x - f x) (C/√t - g t) t := by
    have hp : 0 < t := lt_of_lt_of_le zero_lt_one (hR.trans ht)
    convert ((Real.hasDerivAt_sqrt hp.ne').const_mul (2*C)).sub (hf t ht) using 1
    field_simp
  have ht : MonotoneOn (fun x => 2*C*√x - f x) (Ici R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (f' := fun x => C/√x - g x)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
    intro t ht
    have h₁ : R ≤ t := interior_subset ht
    have hp : 0 < t := lt_of_lt_of_le zero_lt_one (hR.trans h₁)
    exact sub_nonneg.mpr (((le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le (hg t h₁))).trans
      (div_le_div_of_nonneg_left hc (Real.sqrt_pos.mpr hp)
        (Real.sqrt_le_self_iff.mpr (Or.inr (hR.trans h₁)))))
  have hl : 0 ≤ 2*C*√R := by positivity
  have hh : 2*C*√R - f R ≤ 2*C*√r - f r := ht (show R ∈ Ici R from le_rfl) hr hr
  linarith only [hl,hh]

lemma abs_barrier (hR : 1 ≤ R) (hc : 0 ≤ C) (hr : R ≤ r)
    (hf : ∀ t ≥ R, HasDerivAt f (g t) t) (hg : ∀ t ≥ R, |t * g t| ≤ C) :
    |f r| ≤ |f R| + 2*C*√r := by
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    refine (barrier (f := fun t => -f t) (g := fun t => -g t)
      hR hc hr (fun t ht => (hf t ht).neg) ?_).trans
        (add_le_add_left (neg_le_abs _) _)
    intro t ht
    rw [mul_neg]
    exact (neg_le_abs _).trans (hg t ht)
  exact (barrier hR hc hr hf (fun t ht => (le_abs_self _).trans (hg t ht))).trans
    (add_le_add_left (le_abs_self _) _)

variable {X : Fields} {p : Ex} {a : ℝ} (P : Falloff X)

def discrepancy (i : Idx) (r : ℝ) (x : Sph) :=
  r^2 * (X.w i).atPoint r x - r * P.W (pt x) i

lemma derivative (i : Idx) (x : Sph) (r : ℝ) :
    HasDerivAt (fun t => P.discrepancy i t x)
      (2 * r * (X.w i).atPoint r x + r^2 * (X.w.dot i).atPoint r x - P.W (pt x) i) r := by
  have hh := (((hasDerivAt_id' r).pow 2).mul ((X.w i).point_deriv r x)).sub
    ((hasDerivAt_id' r).mul_const (P.W (pt x) i))
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul] using! hh

lemma uniform_connection (s : X.Solves p a) (i : Idx) :
    ∃ B ≥ 0, ∀ᶠ r : ℝ in atTop, ∀ x : Sph,
      √r * |r * (X.w i).atPoint r x - P.W (pt x) i| ≤ B := by
  obtain ⟨C,hc,ht⟩ := P.transport s i
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.and (eventually_ge_atTop 1))
  have hi : Continuous (P.discrepancy i R) :=
    (continuous_const.mul ((X.w i).point_cont R)).sub
      (continuous_const.mul ((P.W_smooth i).continuous.comp continuous_pt))
  let F : C(Sph,ℝ) := ⟨_,hi⟩
  refine ⟨‖F‖ + 2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  intro x
  have h₁ := (hR R le_rfl).2
  have h₂ := (hR r hr).2
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one h₂
  have hb := abs_barrier h₁ hc hr (fun t _ => P.derivative i x t)
    (fun t ht => (hR t ht).1 x)
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
  rw [← mul_assoc,Real.mul_self_sqrt hp.le,← abs_of_pos hp,← abs_mul]
  rw [show |r| = r from abs_of_pos hp]
  rw [show r * (r * (X.w i).atPoint r x - P.W (pt x) i) = P.discrepancy i r x by
    unfold discrepancy; ring]
  have h₃ : |P.discrepancy i R x| ≤ √r * ‖F‖ :=
    (F.norm_coe_le_norm x).trans (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr h₂))
  exact hb.trans (by linarith only [h₃])

lemma connection_order (s : X.Solves p a) (x : Sph) :
    Tendsto (fun r : ℝ => r • Smooth.connection X (r,pt x)) atTop (𝓝 (P.W (pt x))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨B,_,hb⟩ := P.uniform_connection s i
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := B)).div_atTop Real.tendsto_sqrt_atTop)
  filter_upwards [hb,eventually_gt_atTop 0] with r hr hp
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr ((mul_comm _ _).trans_le (hr x))

end Falloff

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
