module

public import NullPenrose.Uniformization.FGRestCoulomb

/-!
# Recovering the intrinsic sheet from the finite radial fields

On any normalized finite strip the dyonic equations determine the
initial derivative of the radius. Its value removes the affine scaling,
and the torsion at the first sphere fixes the derivative of the scaling.
Arbitrarily long original-affine segments then recover the radial fields
at every finite point on the common sheet.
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

open EM NullPenrose.ChargedPenrose AffineChart

open NullPenrose.ChargedPenrose Coulomb Polar
namespace Unscale

variable {P : Sheet} {S : Physical} {D : RN.Maxwell.Field}
    (R : P.Restriction S Diffeo.identity) (h : D.Dyonic S)

include R h


omit R in
lemma ray (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    Rest.ray S x s = s + S.aC := by
  obtain ⟨w,hw⟩ := represents x
  rw [Rest.ray_eq S hw hs]
  exact h.round.radius w hs.1

lemma scale (x : Sph) : R.scale (pt x) = P.speed x := by
  have ht := time_pos S x
  have hu := uniqueDiffOn_Icc ht 0 (left_mem_Icc.mpr ht.le)
  have hv := (Sheet.Restriction.initialSlope_deriv S x).hasDerivWithinAt
    (s := Icc 0 (time S x))
  have hd := ((hasDerivAt_id' (0:ℝ)).add_const S.aC).hasDerivWithinAt
    (s := Icc 0 (time S x))
  have hs := hv.derivWithin hu
  rw [(hd.congr (fun t ht => ray h x ht) (ray h x (left_mem_Icc.mpr ht.le))).derivWithin hu]
    at hs
  have hh := R.speed_eq RoundLevel.identity_oriented x
  rw [← hs,mul_one,Diffeo.Oriented.measure_eq,Diffeo.jacobian_identity,Real.sqrt_one,div_one] at hh
  exact hh.symm

lemma initial_torsion (x : Sph) :
    P.w x = (P.speed x)⁻¹ • tgrad (P.speed ∘ pole) (pt x) := by
  let I : P.InitialGauge := ⟨R.scale,R.smooth,R.positive,scale R h⟩
  have he : P.w x + I.weight x = 0 := by
    let u := P.w x + I.weight x
    have hu : u ⬝ᵥ pt x = 0 := by rw [show u = _ from rfl,add_dotProduct,P.tangent,
      I.weight_tangent,zero_add]
    have hc : connection S x 0 = 0 := h.connection _ (pt_dot_self x) 0
      ⟨le_rfl,(time_pos _ _).le⟩
    have ht := R.torsion x u hu
    rw [hc,zero_dotProduct] at ht
    change 0 = P.w x ⬝ᵥ fderiv ℝ id (pt x) u + I.weight x ⬝ᵥ u at ht
    rw [fderiv_id,ContinuousLinearMap.id_apply,← add_dotProduct] at ht
    exact dotProduct_self_eq_zero.mp ht.symm
  rw [I.weight_eq,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he


lemma initial_pressure (x : Sph) : P.p x = 0 := by
  have hp := R.pressure x
  rw [h.pressure _ (pt_dot_self _)] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (R.positive x).ne'

lemma metric (x : Sph) {t : ℝ} (ht : 0 ≤ t)
    (he : t * R.scale (pt x) ≤ time S x) :
    ∀ u v, u ⬝ᵥ pt x = 0 → v ⬝ᵥ pt x = 0 →
      P.q x t u ⬝ᵥ v = (S.aC + P.speed x * t)^2 * (u ⬝ᵥ v) := by
  obtain ⟨w,hw⟩ := represents x
  have hx : skyPt w = x := sph_ext hw
  subst x
  let s := t * R.scale (pt (skyPt w))
  have hs : s ∈ Icc 0 (S.X w).T := by
    rw [← Rest.time_eq S (pt_skyPt w).symm]
    exact ⟨mul_nonneg ht (R.positive _).le,he⟩
  have hp := R.metric w s hs
  have hf : Geometry.pulledAxes Diffeo.identity w = axes w := by
    ext i
    simp [Geometry.pulledAxes,Diffeo.identity]
  dsimp only at hp
  rw [hf,h.saturation.coframe w hs.1,h.delay _ (nVec_dot_self _ _),
    Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,Matrix.one_mul,smul_smul,
    ← sq,show s / R.scale (pt (skyPt w)) = t from mul_div_cancel_right₀ t (R.positive _).ne'] at hp
  apply (Exhaustion.round_iff (axes_frame w) _ _).mp
  rw [← scale R h, mul_comm (R.scale _),add_comm]
  exact hp.symm

lemma energy (x : Sph) {t : ℝ} (ht : 0 ≤ t)
    (he : t * R.scale (pt x) ≤ time S x) :
    P.e x t = D.totalCharge S ^ 2 / (S.aC + P.speed x * t)^4 := by
  let s := t * R.scale (pt x)
  have hs : s ∈ Icc 0 (time S x) := ⟨mul_nonneg ht (R.positive _).le,he⟩
  have hp := R.matter x s hs
  rw [Sheet.Restriction.saturated_shift h.saturation _ hs,
    h.energy _ (pt_dot_self _) s hs,show s/R.scale (pt x) = t from
      mul_div_cancel_right₀ t (R.positive _).ne'] at hp
  rw [← scale R h,mul_comm (R.scale _),add_comm,show (4:ℕ) = 2*2 by norm_num,pow_mul,
    ← div_pow]
  exact hp.symm

end Unscale

namespace Slices

variable {S : Source} {O V : Observer} {ν : ℝ} {W U : TwoForm}
    (m : Matter S W U ν)

/-- Full constrained Reissner–Nordström fields on the entire sheet,
expressed by their values in each normalized Gaussian cylinder. This
includes every positive smooth terminal graph in the original chart. -/
def Complete (O V : Observer) : Prop :=
  ∀ K : Source.Cut, ∃ D : Level m O V K,
    D.Y.normalized.Coulomb (W.pull D.Y.input.map) ν

variable {m}

/-- In the reverse direction constant original-affine terminal times
suffice to recover the intrinsic fields everywhere. -/
lemma recover (h : Complete m O V) :
    RNGeometry (reframe (S.sheet ν) O V) (S.sheet ν).horizon (initialCharge S.M W) := by
  have cover (t : ℝ) (ht : 0 ≤ t) :
      ∃ (K : Source.Cut) (D : Level m O V K), (D.Y.field W).Dyonic (physical D) ∧
        ∀ x : Sph, t * (rest D).scale (pt x) ≤ time (physical D) x := by
    obtain ⟨D,hD⟩ := h (fixed (t+1) (by linarith))
    refine ⟨_,D,dyonic D hD,fun x => ?_⟩
    change _ ≤ D.Y.normalized.S.T (pt x)
    rw [duration]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      ((rest D).positive x).le
  obtain ⟨_,D,hd,_⟩ := cover 0 le_rfl
  refine ⟨fun x => (Unscale.scale (rest D) hd x) ▸ (rest D).positive x,?_,
    Unscale.initial_pressure (rest D) hd,Unscale.initial_torsion (rest D) hd,?_⟩
  · intro x t ht
    obtain ⟨_,E,he,hx⟩ := cover t ht
    rw [← area E]
    exact Unscale.metric (rest E) he x ht (hx x)
  · intro x t ht
    obtain ⟨_,E,he,hx⟩ := cover t ht
    rw [← area E,← charge E]
    exact Unscale.energy (rest E) he x ht (hx x)

theorem complete_iff (m : Matter S W U ν) (ha : 0 < (S.sheet ν).horizon) :
    RNGeometry (reframe (S.sheet ν) O V) (S.sheet ν).horizon (initialCharge S.M W) ↔
      Complete m O V :=
  ⟨fun h K => ⟨level m h ha K,coulomb h ha (level m h ha K) rfl rfl⟩,recover⟩

end Slices
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
