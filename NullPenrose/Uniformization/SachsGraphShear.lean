module

public import NullPenrose.Uniformization.SachsGraphMetric

/-!
# The two-dimensional shear identity

The derivative of the fixed determinant gives zero trace. The
self-adjoint shear therefore squares to half its squared trace
norm times the identity on the tangent plane. This cancels the
quadratic term in the transformed transverse equation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.ShearedFit.Horizon.Gaussian
open Luminosity Ambient NullPenrose.Potential.Schauder

namespace SachsGraph

variable {X : Fields} {p : Ex} {a r : ℝ} {x : Sph} {u v : V3}
variable (Y : Smooth.Orders X) (h : X.Kinematics p a) (hr : a < r)

include h hr

lemma strain_mat (x : Sph) :
    strain X r (pt x) =
      @mat (Sobolev.alpha p) (Sobolev.scale p)
        (@shear (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r) (X.g.dot.sky p r)) x := by
  let s := Sobolev.scale p
  rw [strain,velocity,Smooth.deviation_eq _ p,Smooth.deviation_derivative _ p]
  exact optical_mat (h.deriv_covariant hr) x

lemma strain_entry (x : Sph) (i j : Idx) :
    strain X r (pt x) (basis j) i =
      Ambient.raise (pert X r) (X.g.dot.atRadius r) i j (pt x) / 2 := by
  let s := Sobolev.scale p
  rw [strain_mat h hr,mat_basis]
  exact (raise_shear (X.g.sky_extends p r) (X.g.dot.sky_extends p r).at_one
    (h.deriv_covariant hr) i j x).symm

lemma strain_kernel (x : Sph) : strain X r (pt x) (pt x) = 0 := by
  rw [strain,optical,smul_apply,ContinuousLinearMap.comp_apply,velocity_kernel h hr,
    map_zero,smul_zero]

lemma strain_trace (x : Sph) : trace3 (strain X r (pt x)) = 0 := by
  let s := Sobolev.scale p
  have hd := (area_deriv (X.g.sky_deriv p r)
    (mem_of_superset (Ioi_mem_nhds hr) fun _ ht => h.covariant ht)
    (mem_of_superset (Ioi_mem_nhds hr) fun _ ht => h.unit_area ht)).1
  have hz := (twice_trace_shear (h.covariant hr) (h.deriv_covariant hr)).trans hd
  have he := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  rw [strain_mat h hr,trace3_mat,he,Scalar.zero_apply]

lemma kappa_strain (x : Sph) :
    X.kappa r (pt x) = r / 2 * (quadratic (strain X r (pt x)) + 2 * X.j.atPoint r x) := by
  let s := Sobolev.scale p
  rw [Fields.kappa,traceSq_eq (X.g.sky_extends p r) (X.g.dot.sky_extends p r).at_one
    (h.deriv_covariant hr),strain_mat h hr,quadratic,trace3_comp]
  rfl

include Y

lemma strain_tan (x : Sph) (b : V3) : strain X r (pt x) b ⬝ᵥ pt x = 0 := by
  rw [strain,optical,smul_apply,ContinuousLinearMap.comp_apply,smul_dotProduct,
    (h.geometry Y x hr).dual_tangent (velocity_tan h hr x b),smul_zero]

lemma strain_lower (x : Sph) (b : V3) :
    metric X r (pt x) (strain X r (pt x) b) = (1/2:ℝ) • velocity X r (pt x) b := by
  rw [strain,optical,smul_apply,ContinuousLinearMap.comp_apply,map_smul,
    metric,(h.geometry Y x hr).inverse (velocity_tan h hr x b)]

lemma strain_pair (x : Sph) (b c : V3) :
    metric X r (pt x) b ⬝ᵥ strain X r (pt x) c = (velocity X r (pt x) b ⬝ᵥ c) / 2 := by
  rw [metric_symm h hr,strain_lower Y h hr,smul_dotProduct,smul_eq_mul,velocity_symm h hr]
  ring

lemma strain_symm (x : Sph) (b c : V3) :
    metric X r (pt x) b ⬝ᵥ strain X r (pt x) c =
      metric X r (pt x) c ⬝ᵥ strain X r (pt x) b := by
  rw [strain_pair Y h hr,strain_pair Y h hr,velocity_symm h hr]

lemma velocity_trace (F : Dyad x (metric X r (pt x)) u v) :
    velocity X r (pt x) v ⬝ᵥ v = -(velocity X r (pt x) u ⬝ᵥ u) := by
  have he := strain_trace h hr x
  rw [F.trace,strain_kernel h hr,zero_dotProduct,add_zero,
    dotProduct_comm (strain X r (pt x) u),dotProduct_comm (strain X r (pt x) v),
    strain_pair Y h hr,strain_pair Y h hr] at he
  linarith only [he]

lemma strain_columns (F : Dyad x (metric X r (pt x)) u v) :
    let α := (velocity X r (pt x) u ⬝ᵥ u)/2
    let β := (velocity X r (pt x) u ⬝ᵥ v)/2
    strain X r (pt x) u = α • u + β • v ∧ strain X r (pt x) v = β • u - α • v := by
  dsimp only
  constructor
  · exact (F.expand (strain_tan Y h hr x u)).trans (by
      rw [strain_pair Y h hr,strain_pair Y h hr,velocity_symm h hr x v u])
  · exact (F.expand (strain_tan Y h hr x v)).trans (by
      rw [strain_pair Y h hr,strain_pair Y h hr,velocity_trace Y h hr F,neg_div,
        neg_smul,sub_eq_add_neg])

lemma strain_square_components (F : Dyad x (metric X r (pt x)) u v) :
    quadratic (strain X r (pt x)) =
      ((velocity X r (pt x) u ⬝ᵥ u)^2 + (velocity X r (pt x) u ⬝ᵥ v)^2) / 2 := by
  obtain ⟨hu,hv⟩ := strain_columns Y h hr F
  rw [quadratic,F.trace]
  simp only [ContinuousLinearMap.comp_apply,strain_kernel h hr,map_zero,zero_dotProduct,add_zero,
    hu,hv,map_add,map_sub,map_smul,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_comm u (metric X r (pt x) u),dotProduct_comm v (metric X r (pt x) u),
    dotProduct_comm u (metric X r (pt x) v),dotProduct_comm v (metric X r (pt x) v),
    F.huu,F.hvv,F.huv,F.hvu]
  ring

lemma strain_square (x : Sph) {b : V3} (hb : b ⬝ᵥ pt x = 0) :
    strain X r (pt x) (strain X r (pt x) b) =
      (quadratic (strain X r (pt x))/2) • b := by
  obtain ⟨u,v,F⟩ := exists_dyad Y h hr x
  obtain ⟨hu,hv⟩ := strain_columns Y h hr F
  rw [F.expand hb,strain_square_components Y h hr F]
  simp only [map_add,map_sub,map_smul,hu,hv]
  module

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
