module

public import NullPenrose.Uniformization.SachsGraphFrame
public import NullPenrose.Uniformization.BondiAboveGeometry

/-!
# Luminosity coefficients and dual frames

The normalized metric is represented by a continuous linear map on
the ambient space. Its radial derivative and the inverse restricted
to the tangent plane agree with the corresponding indexed fields.
The normal component of the augmented inverse is retained explicitly.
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

def metric (X : Fields) (r : ℝ) (y : V3) := angular y (Smooth.deviation X (r,y))

def velocity (X : Fields) (r : ℝ) (y : V3) :=
  fderiv ℝ (Smooth.deviation X) (r,y) (1,0)

def inv (X : Fields) (r : ℝ) (y : V3) := reciprocal (Smooth.deviation X (r,y))

def strain (X : Fields) (r : ℝ) (y : V3) :=
  optical (Smooth.deviation X (r,y)) (velocity X r y)

def pert (X : Fields) (r : ℝ) := X.g.atRadius r - sphere

variable {X : Fields} {p : Ex} {a r : ℝ} {x : Sph} {u v : V3}

lemma metric_smooth (X : Fields) {n : ℕ∞} :
    ContDiff ℝ n (fun z : Base3 => metric X z.1 z.2) :=
  (projection.comp contDiff_snd).add ((Smooth.deviation_smooth X).of_le (by simp))

lemma velocity_smooth (X : Fields) {n : ℕ∞} :
    ContDiff ℝ n (fun z : Base3 => velocity X z.1 z.2) :=
  ((Smooth.deviation_smooth X).fderiv_right (by simp)).clm_apply contDiff_const

lemma inv_smooth (X : Fields) {n : ℕ∞} :
    ContDiff ℝ n (fun z : Base3 => inv X z.1 z.2) :=
  reciprocal_smooth.comp ((Smooth.deviation_smooth X).of_le (by simp))

lemma strain_smooth (X : Fields) {n : ℕ∞} :
    ContDiff ℝ n (fun z : Base3 => strain X z.1 z.2) :=
  (contDiff_const (c := (1/2:ℝ))).smul ((inv_smooth X).clm_comp (velocity_smooth X))

lemma metric_slice (X : Fields) (r : ℝ) {n : ℕ∞} : ContDiff ℝ n (metric X r) :=
  (metric_smooth X).comp (f := fun y => (r,y)) (contDiff_const.prodMk contDiff_id)

lemma velocity_slice (X : Fields) (r : ℝ) {n : ℕ∞} : ContDiff ℝ n (velocity X r) :=
  (velocity_smooth X).comp (f := fun y => (r,y)) (contDiff_const.prodMk contDiff_id)

lemma metric_radial (X : Fields) (r : ℝ) (y : V3) :
    HasDerivAt (fun t => metric X t y) (velocity X r y) r := by
  have hd := (Smooth.deviation_smooth X).differentiable (by simp) (r,y)
  have he := radial_deriv hd
  change HasDerivAt (fun t => Smooth.deviation X (t,y)) (velocity X r y) r at he
  exact he.const_add (project y)

lemma metric_component (X : Fields) (r : ℝ) (y : V3) (i j : Idx) :
    metric X r y (basis i) j = X.g.atRadius r i j y := by
  have he : project y (basis i) j = sphere i j y := by
    rw [project_apply,Sobolev.ContinuousGradient.coordinate_dot]
    simp [sphere,basis,Pi.single_apply,eq_comm]
  rw [metric,angular,add_apply,Pi.add_apply,he]
  change sphere i j y + ((fun b => X.g.atRadius r b j y - sphere b j y) ⬝ᵥ basis i) = _
  rw [Sobolev.ContinuousGradient.coordinate_dot,add_sub_cancel]

lemma velocity_component (X : Fields) (r : ℝ) (y : V3) (i j : Idx) :
    velocity X r y (basis i) j = X.g.dot.atRadius r i j y := by
  have hd := hasDerivAt_pi.mp ((metric_radial X r y).clm_apply
    (hasDerivAt_const _ (basis i))) j
  simp only [map_zero,add_zero,metric_component] at hd
  exact hd.unique (Sobolev.slice_hasDeriv (X.g i j).smooth r y)

lemma inv_symm (h : X.Kinematics p a) (hr : a < r) (x : Sph) (i j : Idx) :
    Ambient.inverse (pert X r) i j (pt x) = Ambient.inverse (pert X r) j i (pt x) := by
  let s := Sobolev.scale p
  exact inverse_symmetric (perturbation (h.covariant hr))
    ((X.g.sky_extends p r).sub extends_sphere) x i j

lemma metric_kernel (h : X.Kinematics p a) (hr : a < r) (x : Sph) :
    metric X r (pt x) (pt x) = 0 := by
  let s := Sobolev.scale p
  change SkyFamily.metric X x r _ = _
  rw [SkyFamily.metric_eq _ p]
  exact (h.covariant hr).normal x

lemma metric_symm (h : X.Kinematics p a) (hr : a < r) (x : Sph) (b c : V3) :
    metric X r (pt x) b ⬝ᵥ c = metric X r (pt x) c ⬝ᵥ b := by
  let s := Sobolev.scale p
  change SkyFamily.metric X x r b ⬝ᵥ c = SkyFamily.metric X x r c ⬝ᵥ b
  rw [SkyFamily.metric_eq _ p]
  exact (h.covariant hr).symm x b c

lemma velocity_kernel (h : X.Kinematics p a) (hr : a < r) (x : Sph) :
    velocity X r (pt x) (pt x) = 0 := by
  let s := Sobolev.scale p
  rw [velocity,Smooth.deviation_derivative _ p]
  exact (h.deriv_covariant hr).normal x

lemma velocity_symm (h : X.Kinematics p a) (hr : a < r) (x : Sph) (b c : V3) :
    velocity X r (pt x) b ⬝ᵥ c = velocity X r (pt x) c ⬝ᵥ b := by
  let s := Sobolev.scale p
  rw [velocity,Smooth.deviation_derivative _ p]
  exact (h.deriv_covariant hr).symm x b c

lemma velocity_tan (h : X.Kinematics p a) (hr : a < r) (x : Sph) (b : V3) :
    velocity X r (pt x) b ⬝ᵥ pt x = 0 := by
  rw [velocity_symm h hr,velocity_kernel h hr,zero_dotProduct]

lemma exists_dyad (Y : Smooth.Orders X) (h : X.Kinematics p a) (hr : a < r) (x : Sph) :
    ∃ u v, Dyad x (metric X r (pt x)) u v := by
  have hp : Surface.Positive (metric X r) := by
    refine ⟨metric_slice X r,fun z => ?_,fun z => ?_,fun z => ?_⟩
    · exact (h.geometry Y (skyPt z) hr).block_symm (axes z)
    · have he := (h.geometry Y (skyPt z) hr).block_det (axes_frame z)
      exact zero_lt_one.trans_eq he.symm
    · exact (h.geometry Y (skyPt z) hr).block_trace (axes_frame z)
  obtain ⟨u,v,F,_⟩ := Gauss.exists_chart hp x
  exact ⟨u,v,metric_kernel h hr x,metric_symm h hr x,F.ha,F.hb,F.haa,F.hbb,F.hab⟩

lemma inv_basis (h : X.Kinematics p a) (hr : a < r) (x : Sph) (j : Idx) :
    (fun i => Ambient.inverse (pert X r) i j (pt x)) =
      inv X r (pt x) (project (pt x) (basis j)) + pt x j • pt x := by
  let s := Sobolev.scale p
  have hf := cofactor_covariant (h.covariant hr)
  unfold inv
  rw [reciprocal_metric (A := X.g.sky p r) (x := x) (Smooth.deviation_eq X p r x)
    (project_tan x _), project_apply, map_sub,map_smul,hf.normal,smul_zero,sub_zero]
  ext i
  rw [inv_symm h hr x i j]
  dsimp only [pert,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [((X.g.sky_extends p r).sub extends_sphere).inverse_eq,inverseEntry_eq,mat_basis]

lemma inv_components (Y : Smooth.Orders X) (h : X.Kinematics p a) (hr : a < r)
    (F : Dyad x (metric X r (pt x)) u v) (i j : Idx) :
    Ambient.inverse (pert X r) i j (pt x) =
      u i * u j + v i * v j + pt x i * pt x j := by
  have hi := congrFun (inv_basis h hr x j) i
  have hk : project (pt x) (basis j) ⬝ᵥ pt x = 0 := dot_flip (project_tan x _)
  have hf : metric X r (pt x) =
      angular (pt x) (Smooth.deviation X (r,pt x)) := rfl
  rw [hi, inv]
  have hu : project (pt x) (basis j) ⬝ᵥ u = u j := by
    rw [dotProduct_comm,project_apply,dotProduct_sub,dotProduct_smul,F.hu,smul_zero,
      sub_zero,Sobolev.ContinuousGradient.coordinate_dot]
  have hv : project (pt x) (basis j) ⬝ᵥ v = v j := by
    rw [dotProduct_comm,project_apply,dotProduct_sub,dotProduct_smul,F.hv,smul_zero,
      sub_zero,Sobolev.ContinuousGradient.coordinate_dot]
  rw [F.raised (h.geometry Y x hr) hf hk, hu,hv]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
