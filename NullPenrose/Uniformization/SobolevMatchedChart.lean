module

public import NullPenrose.Uniformization.SobolevBondi
public import NullPenrose.Uniformization.SobolevHessian
public import NullPenrose.Uniformization.FGConformalChart

/-!
# A Sobolev chart matched to a classical terminal radius

The generator metric and the two round-coordinate radii determine
the pullback metric directly. The angular map is initially just C¹
with first derivatives in the Sobolev algebra. No derivatives of
the matching identities are included in the data.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


/-- One matched luminosity cut. -/
structure SkyChart (p : Ex) where
  A : TensorAt p
  G : Two
  e : GaugeAt p
  r : ℝ
  M : FG.RoundMetric
  positive : 0 < r
  covariant : @Covariant (Sobolev.alpha p) (Sobolev.scale p) A
  area : @UnitArea (Sobolev.alpha p) (Sobolev.scale p) A
  extendsMetric : @Extends (Sobolev.alpha p) (Sobolev.scale p) 2 A G
  conformal : @Uniformizes (Sobolev.alpha p) (Sobolev.scale p) A e
  φ : Sph ≃ₜ Sph
  inv : V3 → V3
  inv_smooth : ContDiff ℝ 1 inv
  map : ∀ x, pt (φ x) = skyAt e (pt x)
  inverse : ∀ y, pt (φ.symm y) = inv (pt y)
  matched : ∀ x, M.R (pt (φ x)) = r * radiusAt e x

namespace SkyChart

variable {p : Ex} (C : SkyChart p)

def F := @ambient (Sobolev.alpha p) (Sobolev.scale p) C.e

def y (x : Sph) := pt (C.φ x)

def scale (x : Sph) := radiusAt C.e x

def H (x : Sph) := C.M.H (C.y x)

def coordF (k : Idx) : ScalarAt p :=
  @directionMap (Sobolev.alpha p) (Sobolev.scale p) C.e k

def coordU (i k : Idx) : ScalarAt p :=
  @directionD (Sobolev.alpha p) (Sobolev.scale p) C.e (i,k)

def U (i : Idx) (x : Sph) : V3 := fun k => Sobolev.values (C.coordU i k) x

def push (x : Sph) : End3 := (fderiv ℝ C.F (pt x)).comp (project (pt x))

lemma scale_pos (x : Sph) : 0 < C.scale x := Real.exp_pos _

lemma R_eq (x : Sph) : C.M.R (C.y x) = C.r * C.scale x := C.matched x

lemma F_smooth : ContDiff ℝ 1 C.F := @ambient_smooth (Sobolev.alpha p) (Sobolev.scale p) C.e

lemma F_eq (x : Sph) : C.F (pt x) = C.y x := by
  let s := Sobolev.scale p
  exact (ambient_pt C.e x).trans (C.map x).symm

lemma y_unit (x : Sph) : C.y x ⬝ᵥ C.y x = 1 := pt_dot_self (C.φ x)

lemma H_tangent (x : Sph) : C.y x ⬝ᵥ C.H x = 0 := C.M.tangent _

lemma U_eq (i : Idx) (x : Sph) :
    C.U i x = fderiv ℝ C.F (pt x) (project (pt x) (basis i)) := by
  let s := Sobolev.scale p
  rw [F, ambient_tangent C.e (project_tan x (basis i))]
  exact funext fun k => directionD_apply C.e x i k

lemma coordF_eq (k : Idx) (x : Sph) : Sobolev.values (C.coordF k) x = C.y x k := by
  let s := Sobolev.scale p
  exact congrFun ((direction_apply_map C.e x).trans (C.map x).symm) k

lemma push_basis (x : Sph) (i : Idx) : C.push x (basis i) = C.U i x := (C.U_eq i x).symm

lemma push_sum (x : Sph) (v : V3) : C.push x v = ∑ i, v i • C.U i x := by
  conv_lhs => rw [← basis_decomp v]
  simp only [map_sum, map_smul, push_basis]

lemma push_normal (x : Sph) : C.push x (pt x) = 0 := by
  rw [push, ContinuousLinearMap.comp_apply, project_self, map_zero]

lemma push_tangent (x : Sph) (v : V3) : C.y x ⬝ᵥ C.push x v = 0 :=
  FG.sphere_derivative C.φ (fun _ => C.F_smooth.differentiable one_ne_zero _)
    C.F_eq x _ (project_tan x v)

lemma U_tangent (i : Idx) (x : Sph) : C.y x ⬝ᵥ C.U i x = 0 := by
  rw [← push_basis, push_tangent]

lemma push_apply (x : Sph) {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    C.push x v = fderiv ℝ C.F (pt x) v := by
  rw [push, ContinuousLinearMap.comp_apply, project_eq hv]

lemma inverse_y (x : Sph) : C.inv (C.y x) = pt x := by
  rw [y, ← C.inverse, Homeomorph.symm_apply_apply]

lemma push_surjective (x : Sph) {v : V3} (hv : C.y x ⬝ᵥ v = 0) :
    ∃ u : V3, pt x ⬝ᵥ u = 0 ∧ C.push x u = v := by
  let u := fderiv ℝ C.inv (C.y x) v
  have hf := C.F_smooth.differentiable one_ne_zero
  have hi := C.inv_smooth.differentiable one_ne_zero
  have hu : pt x ⬝ᵥ u = 0 := by
    have h := FG.sphere_derivative C.φ.symm (fun _ => hi _) (fun t => (C.inverse t).symm)
      (C.φ x) v hv
    rw [Homeomorph.symm_apply_apply] at h
    exact h
  refine ⟨u,hu,?_⟩
  have he : ∀ t : Sph, (C.F ∘ C.inv) (pt t) = pt t := by
    intro t
    rw [Function.comp_apply, ← C.inverse, C.F_eq, y, Homeomorph.apply_symm_apply]
  have h := FG.sphere_identity (C.φ x) ((hf _).comp _ (hi _)) he v hv
  change fderiv ℝ (C.F ∘ C.inv) (C.y x) v = v at h
  rw [fderiv_comp _ (hf _) (hi _), ContinuousLinearMap.comp_apply, C.inverse_y] at h
  rw [C.push_apply x hu]
  exact h

lemma push_injective (x : Sph) {u v : V3} (hu : pt x ⬝ᵥ u = 0)
    (hv : pt x ⬝ᵥ v = 0) (he : C.push x u = C.push x v) : u = v := by
  have hf := C.F_smooth.differentiable one_ne_zero
  have hi := C.inv_smooth.differentiable one_ne_zero
  have hinv : ∀ t : Sph, (C.inv ∘ C.F) (pt t) = pt t :=
    fun t => by rw [Function.comp_apply,C.F_eq,C.inverse_y]
  have h (w : V3) (hw : pt x ⬝ᵥ w = 0) : fderiv ℝ C.inv (C.y x) (C.push x w) = w := by
    have hi' := FG.sphere_identity x ((hi _).comp _ (hf _)) hinv w hw
    rw [fderiv_comp _ (hi _) (hf _), ContinuousLinearMap.comp_apply, C.F_eq] at hi'
    rw [C.push_apply x hw]
    exact hi'
  rw [← h u hu, he, h v hv]

lemma ext (x : Sph) {v : V3} (hv : C.y x ⬝ᵥ v = 0)
    (h : ∀ i, v ⬝ᵥ C.U i x = 0) : v = 0 := by
  obtain ⟨u,_,hu⟩ := C.push_surjective x hv
  have he : v ⬝ᵥ C.push x u = 0 := by
    rw [push_sum,dotProduct_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul,h,smul_zero]
  rw [hu] at he
  exact dotProduct_self_eq_zero.mp he

def g (x : Sph) (u v : V3) := @mat (Sobolev.alpha p) (Sobolev.scale p) C.A x u ⬝ᵥ v

lemma push_metric (x : Sph) (u v : V3) :
    C.g x u v = C.scale x ^ 2 * (C.push x u ⬝ᵥ C.push x v) := by
  let s := Sobolev.scale p
  have he := C.conformal x _ _ (project_tan x u) (project_tan x v)
  have hu : mat C.A x (project (pt x) u) = mat C.A x u := by
    rw [project_apply, map_sub, map_smul, C.covariant.normal, smul_zero, sub_zero]
  have hv : mat C.A x u ⬝ᵥ project (pt x) v = mat C.A x u ⬝ᵥ v := by
    rw [dotProduct_comm _ (project _ _), project_symm, project_eq
      ((dotProduct_comm _ _).trans (tangential C.covariant x u))]
  rw [hu,hv,two_mul,Real.exp_add] at he
  rw [g, he, push, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    F, ambient_tangent C.e (project_tan x u), ambient_tangent C.e (project_tan x v), sq]
  rfl

lemma U_metric (x : Sph) (i j : Idx) :
    C.G i j (pt x) = C.scale x ^ 2 * (C.U i x ⬝ᵥ C.U j x) := by
  let s := Sobolev.scale p
  have h := C.push_metric x (basis i) (basis j)
  rw [g, Sobolev.ContinuousGradient.coordinate_dot, mat_basis, push_basis, push_basis] at h
  exact (C.extendsMetric.eq i j x).trans h

lemma U_cont (i : Idx) : Continuous (C.U i) :=
  continuous_pi fun k => (Sobolev.values (C.coordU i k)).continuous

lemma y_cont : Continuous C.y := continuous_pt.comp C.φ.continuous

lemma H_cont : Continuous C.H := C.M.cH.continuous.comp C.y_cont

lemma scale_cont : Continuous C.scale :=
  Real.continuous_exp.comp (Sobolev.values C.e.1).continuous

lemma U_dot (x : Sph) (i j : Idx) :
    C.U i x ⬝ᵥ C.U j x = C.G i j (pt x) / C.scale x ^ 2 :=
  (eq_div_iff (sq_pos_of_pos (C.scale_pos x)).ne').mpr
    ((mul_comm _ _).trans (C.U_metric x i j).symm)

lemma grad_F :
    ∀ᵐ x ∂skyMeasure, ∀ i k, Sobolev.weakGrad p (C.coordF k) x i = C.U i x k := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
  have hf : ContDiff ℝ 1 (fun v => C.F v k) := (coord k).contDiff.comp C.F_smooth
  have he (x : Sph) : Sobolev.values (C.coordF k) x = C.F (pt x) k := by
    rw [C.coordF_eq,C.F_eq]
  filter_upwards [Sobolev.gradient_ae (C.coordF k) i hf he] with x hx
  rw [hx, U_eq, Sobolev.tangentD, coord_der (C.F_smooth.differentiable one_ne_zero _)]

def dU (i j : Idx) (x : Sph) : V3 := fun k => Sobolev.weakGrad p (C.coordU j k) x i

theorem torsion :
    ∀ᵐ x ∂skyMeasure, ∀ i j, C.dU i j x - C.dU j i x =
      pt x i • C.U j x - pt x j • C.U i x := by
  have h (k : Idx) := Sobolev.Hessian.symmetry_ae (f := C.coordF k)
    (D := fun j => C.coordU j k) (C.grad_F.mono fun _ hx i => hx i k)
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro i j
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dU, U]
  linarith only [hx k i j]

end SkyChart

end

end NullPenrose.Uniformization.Bondi.Luminosity
