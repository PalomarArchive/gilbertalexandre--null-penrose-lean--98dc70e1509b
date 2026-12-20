module

public import NullPenrose.Uniformization.FGGauge

/-!
# Vanishing of the AdS matter and normal connection terms

The energy estimate gives one subsequence on which almost every
generator has vanishing cost. Continuity of the common fields removes
the exceptional directions. The momentum equation then fixes the
normal connection along each tilted, rescaled finite generator.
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

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


variable {S : ℕ → Physical} {C : Clock S} {a : ℝ}

namespace Gauge

/-- Equality constraints in the common initial affine gauge.
The full pressure, optical tensors and mixed current are recovered below. -/
structure Radial (G : Gauge C) (a : ℝ) : Prop where
  affine : C.Affine a
  pressure : ∀ x, G.p₀ x = 0
  torsion : ∀ x, G.w₀ x = 0
  energy : ∀ x s, 0 ≤ s → G.e x s = 0

variable (G : Gauge C)

theorem zero_on_ray (ha : 0 < a) (h : C.Affine a) {x : Sph}
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hT : Tendsto (fun n => time (S n) x) atTop atTop) (hg : Good (S ∘ k) a x) :
    G.p₀ x = 0 ∧ G.w₀ x = 0 ∧ ∀ s, 0 ≤ s → G.e x s = 0 := by
  have h0 (s : ℝ) (hs : 0 ≤ s) : G.cost a x s = 0 :=
    hg.rate_vanish (hT.comp hk) (G.cost_cont ha x)
      (fun _ hs' => (G.rate_limit h ha x hT hs').comp hk) hs
  have he₀ : 0 ≤ G.e x 0 := ge_of_tendsto (G.matter_limit h x hT le_rfl)
    (Eventually.of_forall (fun _ => matter_nonneg _ _ ⟨le_rfl,(time_pos _ _).le⟩))
  have hw : G.w₀ x = 0 := by
    have hz := h0 0 le_rfl
    simp only [cost,zero_add,inv_smul_smul₀ (pow_ne_zero 2 ha.ne')] at hz
    apply dotProduct_self_eq_zero.mp
    exact le_antisymm (by linarith [mul_nonneg (sq_nonneg a) he₀])
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  refine ⟨tendsto_nhds_unique ((G.pressure_limit h x).comp hk) (hg.pressure_limit ha),hw,?_⟩
  intro s hs
  have hz := h0 s hs
  simp only [cost,hw,smul_zero,zero_dotProduct,zero_add] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem radial_of_good (ha : 0 < a)
    (hcap : ∀ x, Tendsto (fun n => time (S n) x + intercept (S n) x) atTop atTop)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hg : ∀ᵐ x ∂skyMeasure, Good (S ∘ k) a x) : G.Radial a := by
  let _ := round_sky_full_support
  have h : C.Affine a := C.affine hcap hk hg
  have hh : ∀ᵐ x ∂skyMeasure, G.p₀ x = 0 ∧ G.w₀ x = 0 ∧ ∀ s, 0 ≤ s → G.e x s = 0 :=
    hg.mono fun x hx => G.zero_on_ray ha h hk (h.time_limit x (hcap x)) hx
  refine ⟨h,fun x => ?_,fun x => ?_,fun x s hs => ?_⟩
  · exact congrFun (Measure.eq_of_ae_eq
      (show G.p₀ =ᵐ[skyMeasure] (fun _ => 0) from hh.mono fun _ h => h.1)
      G.p_cont continuous_const) x
  · exact congrFun (Measure.eq_of_ae_eq
      (show G.w₀ =ᵐ[skyMeasure] (fun _ => 0) from hh.mono fun _ h => h.2.1)
      G.w_cont continuous_const) x
  · exact congrFun (Measure.eq_of_ae_eq
      (show (fun y => G.e y s) =ᵐ[skyMeasure] (fun _ => 0) from hh.mono fun _ h => h.2.2 s hs)
      (G.e_cont.uncurry_right s) continuous_const) x

namespace Radial

variable {G : Gauge C} (h : G.Radial a)
include h

lemma pressure_zero (n : ℕ) (x : Sph) : (S n).p (pt x) = 0 := by
  rw [G.pressure,h.pressure,mul_zero]

lemma matter_zero (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (S n) x)) :
    Rest.matter (S n) x s = 0 := by
  rw [G.matter_eq h.affine n x hs,h.energy _ _ (div_nonneg hs.1 (C.positive _ _).le)]

lemma initial_connection (n : ℕ) (x : Sph) :
    connection (S n) x 0 = -(C.jac n x)⁻¹ • tgrad (G.measureScale n) (pt x) := by
  obtain ⟨w,hw⟩ := represents x
  apply tangent_ext (axes_frame w)
  · rw [show nVec w.1 w.2 = _ from hw]
    exact tproj_tangent (pt_dot_self _) _
  · rw [show nVec w.1 w.2 = _ from hw,smul_dotProduct,tgrad_tan _ _ (pt_dot_self _),smul_zero]
  ext i
  have ht : axes w i ⬝ᵥ pt x = 0 := by rw [← hw]; exact Screen.tangent (axes_frame w) i
  change connection (S n) x 0 ⬝ᵥ axes w i = _ ⬝ᵥ _
  rw [G.torsion _ _ _ ht,h.torsion,zero_dotProduct,zero_add,G.shift_eq h.affine]

lemma weighted_initial (n : ℕ) (x : Sph) :
    intercept (S n) x • connection (S n) x 0 = -tgrad (S n).u (pt x) := by
  rw [h.initial_connection,G.delay_gradient h.affine,h.affine.intercept_affine,
    smul_smul,mul_neg,mul_right_comm,mul_inv_cancel₀ (C.positive n x).ne',one_mul,neg_smul]

lemma weighted_connection (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (S n) x)) :
    (s + intercept (S n) x) • connection (S n) x s = -tgrad (S n).u (pt x) := by
  have hr := add_pos_of_nonneg_of_pos hs.1 (intercept_pos (S n) x)
  apply smul_right_injective _ hr.ne'
  dsimp only
  rw [smul_smul,← sq,MomentumLaw.connection_law (h.affine.saturated n) x hs,
    sq,mul_smul,h.weighted_initial,add_smul,smul_neg,smul_neg]
  abel

theorem finite_connection (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (S n) x)) :
    connection (S n) x s = -(s + intercept (S n) x)⁻¹ • tgrad (S n).u (pt x) := by
  have hr := add_pos_of_nonneg_of_pos hs.1 (intercept_pos (S n) x)
  rw [neg_smul,← smul_neg,← h.weighted_connection n x hs,inv_smul_smul₀ hr.ne']

end Radial

end Gauge

namespace Exhaustion

variable {A : Data} {B : A.Atlas} {O : Observer} (D : Exhaustion B a)

theorem radial_of_equality (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O)
    (he : A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mν A.nu a ^ 2))
    {C : Clock (D.boosted O)} (G : Gauge C) : G.Radial a := by
  obtain ⟨k,hk,hg⟩ := D.good_rays hn ha ho he
  exact G.radial_of_good ha (D.cap_limit O) hk.tendsto_atTop (hg.mono fun _ h => h.1)

end Exhaustion

end Rest

end NullPenrose.Uniformization.FG
end
