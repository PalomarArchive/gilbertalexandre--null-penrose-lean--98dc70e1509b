module

public import NullPenrose.Uniformization.SachsGraphAngular
public import NullPenrose.Uniformization.SachsGraphShear

/-!
# Angular connection in the ambient frame

The Christoffel tensor is the difference of the physical connection
and the round connection. Packaging its coefficients as a bilinear
map allows contraction in arbitrary tangent directions and keeps the
radial kernel visible in each slot.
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

open Sobolev.ContinuousGradient

lemma axes_induction {P : V3 → Prop} (start : ∀ i, P (basis i))
    (add : ∀ b c, P b → P c → P (b+c)) (scale : ∀ (s : ℝ) b, P b → P (s • b)) (b : V3) :
    P b := by
  have h : b = b 0 • basis 0 + b 1 • basis 1 + b 2 • basis 2 := by
    ext i
    fin_cases i <;> simp [basis]
  rw [h]
  exact add _ _ (add _ _ (scale _ _ (start 0)) (scale _ _ (start 1))) (scale _ _ (start 2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma sum_axes (A : V3 →L[ℝ] E) (v : V3) :
    A v = ∑ i, v i • A (basis i) := by
  rw [show (∑ i, v i • A (basis i)) = A (∑ i, v i • basis i) by rw [map_sum];simp]
  congr 1
  ext i
  simp [Finset.sum_apply,basis,Pi.single_apply,mul_ite]

def byComponents (V : Idx → E) : V3 →L[ℝ] E :=
  ∑ i, (CK.coord i).smulRight (V i)

lemma byComponents_apply (V : Idx → E) (b : V3) :
    byComponents V b = ∑ i, b i • V i := by
  rw [byComponents,sum_apply]
  rfl

lemma byComponents_basis (V : Idx → E) (i : Idx) :
    byComponents V (basis i) = V i := by
  rw [byComponents_apply]
  simp [basis,Pi.single_apply,ite_smul]

lemma byComponents_smooth {A : V3 → Idx → E} (h : ∀ i, ContDiff ℝ 1 (fun y => A y i)) :
    ContDiff ℝ 1 (fun y => byComponents (A y)) := by
  refine contDiff_clm_apply_iff.mpr fun b => ?_
  simp only [byComponents_apply]
  exact ContDiff.sum fun i _ => contDiff_const.smul (h i)

def Γ (X : Fields) (r : ℝ) (y : V3) : V3 →L[ℝ] End3 :=
  byComponents fun i => byComponents fun j l => Ambient.gamma (pert X r) l i j y

lemma Γ_component (X : Fields) (r : ℝ) (y : V3) (i j l : Idx) :
    Γ X r y (basis i) (basis j) l = Ambient.gamma (pert X r) l i j y := by
  simp only [Γ,byComponents_basis]

lemma metric_angular {X : Fields} {p : Ex} {a r : ℝ} (h : X.Kinematics p a) (hr : a < r) :
    Angular (metric X r) := ⟨metric_slice X r,metric_kernel h hr,metric_symm h hr⟩

lemma velocity_angular {X : Fields} {p : Ex} {a r : ℝ} (h : X.Kinematics p a) (hr : a < r) :
    Angular (velocity X r) := ⟨velocity_slice X r,velocity_kernel h hr,velocity_symm h hr⟩

variable {X : Fields} {p : Ex} {a r : ℝ} (h : X.Kinematics p a) (hr : a < r)

lemma Γ_smooth (X : Fields) (r : ℝ) (p : Ex) :
    ContDiff ℝ 1 (Γ X r) := by
  let s := Sobolev.scale p
  unfold Γ
  refine byComponents_smooth fun i => byComponents_smooth fun j => contDiff_pi.mpr fun l => ?_
  exact ((X.g.sky_extends p r).sub extends_sphere).gamma_cont _ _ _

lemma bilinear_diff {B : V3 → V3 →L[ℝ] End3} {y : V3} (h : DifferentiableAt ℝ B y)
    (a b : V3) : fderiv ℝ (fun z => B z b) y a = fderiv ℝ B y a b := by
  rw [fderiv_clm_apply h (differentiableAt_const b)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,fderiv_const_apply,zero_apply,
    map_zero,zero_add,ContinuousLinearMap.flip_apply]

lemma Γ_diff (X : Fields) (r : ℝ) (p : Ex) (y : V3) (i j l : Idx) :
    fderiv ℝ (Γ X r) y (project y (basis i)) (basis j) (basis l) =
      fun k => Sobolev.tangentD i (Ambient.gamma (pert X r) k j l) y := by
  have hd := (Γ_smooth X r p).differentiable one_ne_zero y
  ext k
  have he : Ambient.gamma (pert X r) k j l =
      fun z => CK.coord k (Γ X r z (basis j) (basis l)) :=
    funext fun z => (Γ_component _ _ z j l k).symm
  rw [he,Sobolev.tangentD]
  have hj := hd.clm_apply (differentiableAt_const (basis j))
  have hl := hj.clm_apply (differentiableAt_const (basis l))
  rw [show (fun z => CK.coord k (Γ X r z (basis j) (basis l))) =
      CK.coord k ∘ (fun z => Γ X r z (basis j) (basis l)) from rfl,
    fderiv_comp _ (CK.coord k).differentiableAt hl,(CK.coord k).fderiv,
    ContinuousLinearMap.comp_apply,applied_diff hj,bilinear_diff hd]
  rfl

include h hr

lemma Γ_symm (x : Sph) (b c : V3) :
    Γ X r (pt x) b c = Γ X r (pt x) c b := by
  let s := Sobolev.scale p
  induction b using axes_induction with
  | start i =>
    induction c using axes_induction with
    | start j =>
      ext l
      rw [Γ_component,Γ_component]
      exact gamma_symm (classical_sobolev p) ((X.g.sky_extends p r).sub extends_sphere)
        (perturbation (h.covariant hr)) x l i j
    | add b c hb hc => simp only [map_add,add_apply,hb,hc]
    | scale t b hb => simp only [map_smul,smul_apply,hb]
  | add b c hb hc => simp only [map_add,add_apply,hb,hc]
  | scale t b hb => simp only [map_smul,smul_apply,hb]

lemma Γ_tan (x : Sph) (b c : V3) :
    Γ X r (pt x) b c ⬝ᵥ pt x = 0 := by
  let s := Sobolev.scale p
  induction b using axes_induction with
  | start i =>
    induction c using axes_induction with
    | start j =>
      rw [dotProduct_comm]
      simp only [dotProduct,Γ_component]
      exact gamma_normal_first (classical_sobolev p)
        ((X.g.sky_extends p r).sub extends_sphere) (perturbation (h.covariant hr)) x i j
    | add b c hb hc => simp only [map_add,add_dotProduct,hb,hc,add_zero]
    | scale t b hb => simp only [map_smul,smul_dotProduct,hb,smul_zero]
  | add b c hb hc => simp only [map_add,add_apply,add_dotProduct,hb,hc,add_zero]
  | scale t b hb => simp only [map_smul,smul_apply,smul_dotProduct,hb,smul_zero]

lemma Γ_normal (x : Sph) (b : V3) : Γ X r (pt x) b (pt x) = 0 := by
  let s := Sobolev.scale p
  induction b using axes_induction with
  | start i =>
    ext l
    rw [sum_axes (Γ X r (pt x) (basis i)) (pt x)]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Γ_component,Pi.zero_apply]
    exact gamma_normal_last (classical_sobolev p)
      ((X.g.sky_extends p r).sub extends_sphere) (perturbation (h.covariant hr)) x l i
  | add b c hb hc => simp only [map_add,add_apply,hb,hc,add_zero]
  | scale t b hb => simp only [map_smul,smul_apply,hb,smul_zero]

lemma Γ_trace (x : Sph) (b : V3) : trace3 (Γ X r (pt x) b) = 0 := by
  let s := Sobolev.scale p
  induction b using axes_induction with
  | start i =>
    rw [trace3_apply]
    change ∑ j, Γ X r (pt x) (basis i) (basis j) j = _
    simp only [Γ_component]
    exact gamma_trace (classical_sobolev p) (X.g.sky_extends p r)
      (h.covariant hr) (h.unit_area hr) x i
  | add b c hb hc => rw [map_add,map_add,hb,hc,add_zero]
  | scale t b hb => rw [map_smul,map_smul,hb,smul_zero]

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
