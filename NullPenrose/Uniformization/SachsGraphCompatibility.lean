module

public import NullPenrose.Uniformization.SachsGraphComponents
public import NullPenrose.Uniformization.SachsGraphChart

/-!
# Raising and lowering the angular symbols

The ambient Christoffel tensor is raised using an augmented
inverse. Lowering recovers the Koszul symbol for the round
covariant derivative. This also gives metric compatibility and the
vanishing of the contracted first derivative in the fixed area gauge.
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
variable {X : Fields} {p : Ex} {a r : ℝ} (h : X.Kinematics p a) (hr : a < r)

lemma dQ_entry (X : Fields) (r : ℝ) (y : V3) (k i j : Idx) :
    dQ (metric X r) (basis k) (basis i) (basis j) y =
      Ambient.deriv (X.g.atRadius r) k i j y := by
  have he : X.g.atRadius r i j = fun z => CK.coord j (metric X r z (basis i)) :=
    funext fun z => (metric_component _ _ z i j).symm
  have hd := (metric_slice X r (n := 1)).differentiable one_ne_zero y
  have hi := hd.clm_apply (differentiableAt_const (basis i))
  rw [dQ,Ambient.deriv,coordinate_dot,coordinate_dot,coordinate_dot,coordinate_dot,
    coordinate_dot,metric_component,metric_component,he,Sobolev.tangentD]
  rw [show (fun z => CK.coord j (metric X r z (basis i))) =
      CK.coord j ∘ (fun z => metric X r z (basis i)) from rfl,
    fderiv_comp _ (CK.coord j).differentiableAt hi,(CK.coord j).fderiv,
    ContinuousLinearMap.comp_apply,applied_diff hd]
  rfl

lemma koszul_entry (X : Fields) (p : Ex) (r : ℝ) (y : V3) (i j l : Idx) :
    koszul (metric X r) (basis i) (basis j) (basis l) y =
      Ambient.lower (pert X r) l i j y := by
  let s := Sobolev.scale p
  simp only [koszul,dQ_entry,Ambient.lower,pert,deriv_sub_sphere (X.g.sky_extends p r)]

lemma koszul_add (q : V3 → End3) (y b c d e : V3) :
    koszul q (b+c) d e y = koszul q b d e y + koszul q c d e y ∧
    koszul q b (c+d) e y = koszul q b c e y + koszul q b d e y ∧
    koszul q b c (d+e) y = koszul q b c d y + koszul q b c e y := by
  simp only [koszul,dQ,map_add,add_apply,add_dotProduct,dotProduct_add]
  constructor <;> [ring;constructor <;> ring]

lemma koszul_smul (q : V3 → End3) (y b c d : V3) (t : ℝ) :
    koszul q (t • b) c d y = t * koszul q b c d y ∧
    koszul q b (t • c) d y = t * koszul q b c d y ∧
    koszul q b c (t • d) y = t * koszul q b c d y := by
  simp only [koszul,dQ,map_smul,smul_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  constructor <;> [ring;constructor <;> ring]

include h hr

lemma Γ_lower_basis (x : Sph) (i j l : Idx) :
    metric X r (pt x) (basis l) ⬝ᵥ Γ X r (pt x) (basis i) (basis j) =
      koszul (metric X r) (basis i) (basis j) (basis l) (pt x) := by
  let s := Sobolev.scale p
  rw [koszul_entry _ p,pert,← lower_identity (classical_sobolev p)
    (h.covariant hr) (h.unit_area hr) ((X.g.sky_extends p r).sub extends_sphere)]
  simp only [dotProduct,Γ_component,metric_component,(X.g.sky_extends p r).eq,pert]

lemma Γ_lower (x : Sph) (b c e : V3) :
    metric X r (pt x) e ⬝ᵥ Γ X r (pt x) b c = koszul (metric X r) b c e (pt x) := by
  induction b using axes_induction with
  | start i =>
    induction c using axes_induction with
    | start j =>
      induction e using axes_induction with
      | start k => exact Γ_lower_basis h hr x i j k
      | add b c hb hc =>
        rw [map_add,add_dotProduct,hb,hc,(koszul_add _ _ _ _ _ _).2.2]
      | scale t b hb =>
        rw [map_smul,smul_dotProduct,smul_eq_mul,hb,(koszul_smul _ _ _ _ _ _).2.2]
    | add b c hb hc =>
      rw [map_add,dotProduct_add,hb,hc,(koszul_add _ _ _ _ _ _).2.1]
    | scale t b hb =>
      rw [map_smul,dotProduct_smul,smul_eq_mul,hb,(koszul_smul _ _ _ _ _ _).2.1]
  | add b c hb hc =>
    rw [map_add,add_apply,dotProduct_add,hb,hc,(koszul_add _ _ _ _ _ _).1]
  | scale t b hb =>
    rw [map_smul,smul_apply,dotProduct_smul,smul_eq_mul,hb,(koszul_smul _ _ _ _ _ _).1]

lemma compatible (x : Sph) (b c e : V3) :
    dQ (metric X r) b c e (pt x) =
      metric X r (pt x) e ⬝ᵥ Γ X r (pt x) b c +
        metric X r (pt x) c ⬝ᵥ Γ X r (pt x) b e := by
  rw [Γ_lower h hr,Γ_lower h hr,koszul,koszul,(metric_angular h hr).D_symm x b e c]
  ring

lemma metric_trace {x : Sph} {u v : V3} (F : Dyad x (metric X r (pt x)) u v) (b : V3) :
    dQ (metric X r) b v v (pt x) = -dQ (metric X r) b u u (pt x) := by
  have ht := Γ_trace h hr x b
  rw [F.trace,Γ_normal h hr,zero_dotProduct,add_zero,
    dotProduct_comm (Γ X r (pt x) b u),dotProduct_comm (Γ X r (pt x) b v)] at ht
  rw [compatible h hr,compatible h hr]
  linarith only [ht]

lemma Γ_deriv_normal (x : Sph) {b : V3} (hb : b ⬝ᵥ pt x = 0) (c : V3) :
    fderiv ℝ (Γ X r) (pt x) b c (pt x) = -Γ X r (pt x) c b := by
  have hd := (Γ_smooth X r p).differentiable one_ne_zero (pt x)
  have hc := hd.clm_apply (differentiableAt_const c)
  have he := tangent_congr (F := fun y => Γ X r y c (id y)) (G := fun _ => (0:V3))
    (fun z => Γ_normal h hr z c) (hc.clm_apply differentiableAt_id)
    (differentiableAt_const _) hb
  rw [fderiv_clm_apply hc differentiableAt_id,fderiv_id,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply,bilinear_diff hd,fderiv_const_apply,zero_apply] at he
  exact eq_neg_of_add_eq_zero_right he

lemma Γ_deriv_tan (x : Sph) {b : V3} (hb : b ⬝ᵥ pt x = 0) (c e : V3) :
    fderiv ℝ (Γ X r) (pt x) b c e ⬝ᵥ pt x = -(Γ X r (pt x) c e ⬝ᵥ b) := by
  have hd := (Γ_smooth X r p).differentiable one_ne_zero (pt x)
  have hc := hd.clm_apply (differentiableAt_const c)
  have hg := hc.clm_apply (differentiableAt_const e)
  have he := tangent_congr (F := fun y => Γ X r y c e ⬝ᵥ id y) (G := fun _ => (0:ℝ))
    (fun z => Γ_tan h hr z c e) (by unfold dotProduct; fun_prop)
    (differentiableAt_const _) hb
  rw [dot_diff hg differentiableAt_id,applied_diff hc,bilinear_diff hd,fderiv_id,
    ContinuousLinearMap.id_apply,fderiv_const_apply,zero_apply] at he
  exact eq_neg_of_add_eq_zero_left he

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
