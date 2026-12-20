module

public import NullPenrose.Characteristic.SachsLight

/-!
# Positively oriented luminosity dyads

An oriented dyad is constructed without any global trivialization of the
sphere. The determinant constraint makes its oriented area exactly one.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity

namespace Light

open SachsGraph

lemma oriented_dyad {x : Sph} {B : End3} (h : Riemannian x B) :
    ∃ u v, Dyad x (Rest.Affine.angular (pt x) B) u v ∧ crossProduct u v = pt x := by
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  let g := Rest.Affine.angular (pt x) B
  have hu : u ≠ 0 := by
    intro h'
    have hh := F.hu
    rw [h',zero_dotProduct] at hh
    norm_num at hh
  have hp : 0 < g u ⬝ᵥ u := h.strict _ F.hux hu
  let α := √(g u ⬝ᵥ u)
  let b := g u ⬝ᵥ v
  have ha : 0 < α := Real.sqrt_pos.mpr hp
  have he : g u ⬝ᵥ u = α^2 := (Real.sq_sqrt hp.le).symm
  have hq : α^2 * (g v ⬝ᵥ v) - b^2 = 1 := by rw [← he]; exact h.area F
  have hb : g v ⬝ᵥ u = b := h.symmetric _ _
  have hz : g (pt x) = 0 := by
    simp [g,Rest.Affine.angular,project_apply,h.normal,pt_dot_self]
  refine ⟨α⁻¹ • u,α • v - (b/α) • u,
    ⟨hz,h.symmetric,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [smul_dotProduct,F.hux,smul_zero]
  · rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,F.hux,F.hvx,smul_zero,smul_zero,sub_zero]
  · change g (α⁻¹ • u) ⬝ᵥ _ = _
    rw [map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,he]
    field_simp
  · change g (α • v - (b/α) • u) ⬝ᵥ _ = _
    simp only [map_sub,map_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,hb,he,show g u ⬝ᵥ v = b from rfl]
    field_simp
    linarith only [hq]
  · change g (α • v - (b/α) • u) ⬝ᵥ _ = _
    simp only [map_sub,map_smul,sub_dotProduct,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,hb,he]
    field_simp
    ring
  simp only [map_sub,map_smul,LinearMap.smul_apply,cross_self,F.hx,smul_zero,sub_zero]
  rw [smul_smul]
  simp [ha.ne']

variable {M : Sachs.Metric} {a r : ℝ} {x : Sph} {u v : V3}
  {X : Luminosity.Fields} (H : M.Restriction X a)

include H

lemma form_eq (r : ℝ) (x : Sph) (u v : V3) :
    M.hForm (Sachs.point r x) u v = SachsGraph.metric X r (pt x) u ⬝ᵥ v := by
  have he : u = ∑ i, u i • basis i := by
    ext j
    simp [Finset.sum_apply,basis,Pi.single_apply]
  conv_rhs => lhs; rhs; rw [he]
  rw [map_sum,sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,metric_component,H.metric]
  change (M.h i j).val (Sachs.point r x) * u i * v j =
    u i * (M.h i j).val (Sachs.point r x) * v j
  ring

lemma pair_eq (hr : a < r) (x : Sph) (u v : V3) :
    M.g (Sachs.point r x) (horizontal (r⁻¹ • u)) (horizontal (r⁻¹ • v)) =
      SachsGraph.metric X r (pt x) u ⬝ᵥ v := by
  have hp := H.regular.start.trans hr
  change M.g _ (Sachs.angular _) (Sachs.angular _) = _
  rw [M.g_angular,form_eq H,map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  rw [show (Sachs.point r x).1 = r from rfl]
  field_simp

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
