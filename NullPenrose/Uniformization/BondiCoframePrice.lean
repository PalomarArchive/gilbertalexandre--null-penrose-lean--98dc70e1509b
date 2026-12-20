module

public import NullPenrose.Uniformization.BondiGenerators

/-!
# Rest-frame flux in the optical coframe

The inverse metric in the shear frame is the normalized adjugate of
its Gram matrix. This identifies the complete comparison price and the
dominant cone directly with the two transported matter covectors.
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
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

lemma conjugate_square (M : M2) (v : Plane) :
    RN.sq (Momentum.P M v) = (adj (Mᵀ * M) *ᵥ v) ⬝ᵥ v := by
  simp [RN.sq,Momentum.P,adj,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

lemma adj_dilation (a : ℝ) (M : M2) : adj (a • M) = a • adj M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]

lemma charge_matrix {x : Sph} {U : Fin 2 → V3} (F : Frame (U 0) (U 1) (pt x))
    {B : End3} (h : Riemannian x B) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    (adj (block U (angular (pt x) B)) *ᵥ Momentum.project U v) ⬝ᵥ Momentum.project U v =
      Matter.charge (reciprocal B) v := by
  have hb := reciprocal_matrix F h
  rw [inverse,h.block_det F,inv_one,one_smul] at hb
  rw [← hb,← block_apply F _ hv,Matter.charge,F.dot_eq (reciprocal B v) v,hv]
  simp [Momentum.project,dotProduct,Fin.sum_univ_two]

namespace Rays

variable {O : Observer} {D : Gauge} {S : Expansion} {T : Radiation} (h : Rays O D S T)
variable (ω : RN.Angle) {s : ℝ}
include h

lemma projected_square (hs : 0 ≤ s) {v : V3} (hv : v ⬝ᵥ pt (sourceAt O ω) = 0) :
    RN.sq (Momentum.P ((h.ray ω).M s)
      (factor O (sourceAt O ω) • Momentum.project (frameAt O ω) v)) =
    distance O D ω s ^ 2 * (factor O (sourceAt O ω) ^ 2 *
      Matter.charge (D.cometric O S s (pt (sourceAt O ω))) v) := by
  rw [conjugate_square,h.ray_gram ω hs,Transport.metric,adj_dilation,Matrix.smul_mulVec,
    Matrix.mulVec_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,charge_matrix (frameAt_frame O ω) (B := S.A (position O D ω s)) (h.normalized hs _) hv]
  rw [_root_.sq (factor _ _),mul_assoc (factor _ _)]
  rfl

lemma connection_square (hs : 0 ≤ s) :
    RN.sq (h.smoothData.connection ω s) / (h.ray ω).ρ s =
      D.connectionSq O S s (skyPt ω) := by
  change RN.sq (Momentum.P ((h.ray ω).M s) (h.smoothData.w ω s)) / _ = _
  rw [h.projected_connection,h.projected_square ω hs (D.connection_tan O S _ _),
    h.ray_density ω hs,mul_div_cancel_left₀ _ (sq_pos_of_pos (distance_pos O D ω hs)).ne']
  rfl

theorem price_eq (hs : 0 ≤ s) :
    h.smoothData.price ω s = D.flux O S T s (skyPt ω) := by
  change RN.sq (h.smoothData.connection ω s) / (h.ray ω).ρ s +
    (h.ray ω).ρ s * D.incoming O S T s (pt (sourceAt O ω)) = _
  rw [h.connection_square ω hs,h.ray_density ω hs]
  rfl

lemma mixed_square (hs : 0 ≤ s) :
    RN.sq (displacement ((h.ray ω).M s) (h.smoothData.mixed ω s)) =
      Matter.charge (D.cometric O S s (pt (sourceAt O ω)))
        (D.mixedFlux O T s (pt (sourceAt O ω))) / radius O D ω s ^ 2 := by
  have ht := (D.cone O S T hs (h.normalized hs) (h.matter s hs) (sourceAt O ω)).2
  have he (c : ℝ) (v : Plane) : RN.sq (c • v) = c^2 * RN.sq v := by
    simp [RN.sq,mul_pow,mul_add]
  rw [displacement,he,h.projected_mixed,h.projected_square ω hs ht,
    h.ray_matrix,h.determinant ω hs,radius_eq]
  have hd := distance_pos O D ω hs
  have hf := factor_positive O (sourceAt O ω)
  field_simp

theorem cone (hs : 0 ≤ s) : 0 ≤ h.smoothData.e (s,RN.sky ω) ∧
    RN.sq (displacement ((h.ray ω).M s) (h.smoothData.mixed ω s)) ≤
      4 * (h.ray ω).j s * h.smoothData.e (s,RN.sky ω) := by
  have ht := (D.cone O S T hs (h.normalized hs) (h.matter s hs) (sourceAt O ω)).1
  refine ⟨ht.incoming_nonneg,?_⟩
  rw [h.mixed_square ω hs,div_le_iff₀ (sq_pos_of_pos (radius_pos O D ω hs))]
  exact ht.cone.trans_eq (by
    change 4 * radius O D ω s ^ 2 * ((h.ray ω).j s * h.smoothData.e (s,RN.sky ω)) = _
    ring)

lemma radial_integrable
    (hr : ∀ y, IntegrableOn (fun t => D.flux O S T t y) (Ioi 0)) :
    IntegrableOn (h.smoothData.price ω) (Ioi 0) :=
  (hr (skyPt ω)).congr_fun (fun _ ht => (h.price_eq ω (le_of_lt ht)).symm) measurableSet_Ioi

lemma flat_eq :
    D.flat O S T (skyPt ω) = (h.ray ω).u + (h.ray ω).ρ 0 * h.smoothData.p (RN.sky ω) +
      h.smoothData.cost ω := by
  rw [Gauge.flat,h.ray_density ω le_rfl,h.initial_pressure]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => (h.price_eq ω (le_of_lt ht)).symm

lemma intercept_integrable :
    Integrable (fun ω => (h.ray ω).u) skyProb :=
  integrable_skyProb ((delay_smooth O D).continuous.comp
    (continuous_pt.comp continuous_skyPt)).continuousOn

lemma lower_integrable (hr : RegularFields S T) :
    Integrable (fun ω => (h.ray ω).ρ 0 * h.smoothData.p (RN.sky ω)) skyProb := by
  have hd : Continuous (fun ω => distance O D ω 0) :=
    (D.radius_smooth le_rfl).continuous.comp
      ((continuous_pt.comp (Rest.sky O).symm.continuous).comp continuous_skyPt)
  have hp : Continuous (fun ω => h.smoothData.p (RN.sky ω)) :=
    (h.pressure_cont hr).comp (continuous_pt.comp continuous_skyPt)
  simp_rw [h.ray_density _ le_rfl]
  exact integrable_skyProb ((hd.pow 2).mul hp).continuousOn

lemma angular_integrable (hr : RegularFields S T) (hi : Integrable (D.flat O S T) skyMeasure) :
    Integrable h.smoothData.cost skyProb := by
  have he : Integrable (fun ω => D.flat O S T (skyPt ω)) skyProb :=
    (integrable_map_measure hi.aestronglyMeasurable continuous_skyPt.measurable.aemeasurable).mp hi
  refine (he.sub (h.intercept_integrable.add (h.lower_integrable hr))).congr ?_
  exact Eventually.of_forall fun ω => by
    simp only [Pi.sub_apply,Pi.add_apply,h.flat_eq,add_sub_cancel_left]

end Rays

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
