module

public import NullPenrose.Uniformization.SachsGraphRicci
public import NullPenrose.Uniformization.SachsGraphBrioschi

/-!
# Identification of the luminosity curvature with the chart curvature

Differentiate the lowered connection, then use compatibility to
absorb the quadratic commutator. The two ordered sectional curvatures
together give the hemisphere formula. This argument uses no auxiliary
uniformization of the luminosity cut.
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

lemma Γ_lower_diff {b c d e : V3} (hb : b ⬝ᵥ pt x = 0) (hc : c ⬝ᵥ pt x = 0)
    (hd : d ⬝ᵥ pt x = 0) (he : e ⬝ᵥ pt x = 0) :
    metric X r (pt x) e ⬝ᵥ covΓ X r (pt x) b c d +
      metric X r (pt x) e ⬝ᵥ Γ X r (pt x) b (Γ X r (pt x) c d) =
      fderiv ℝ (koszul (metric X r) c d e) (pt x) b -
        metric X r (pt x) (Γ X r (pt x) c d) ⬝ᵥ Γ X r (pt x) b e := by
  have hq := (metric_slice X r (n := 1)).differentiable one_ne_zero (pt x)
  have hm := hq.clm_apply (differentiableAt_const e)
  have hg := (Γ_smooth X r p).differentiable one_ne_zero (pt x)
  have hg' := hg.clm_apply (differentiableAt_const c)
  have hγ := hg'.clm_apply (differentiableAt_const d)
  have hi := tangent_congr
    (F := fun y => metric X r y e ⬝ᵥ Γ X r y c d) (G := koszul (metric X r) c d e)
    (fun z => Γ_lower h hr z c d e) (by unfold dotProduct;fun_prop)
    ((koszul_smooth (metric_angular h hr).smooth c d e).differentiable one_ne_zero _) hb
  rw [dot_diff hm hγ,applied_diff hq,applied_diff hg',bilinear_diff hg,
    ← dQ_tan _ hb he (Γ_tan h hr x c d), compatible h hr] at hi
  have hn : metric X r (pt x) e ⬝ᵥ pt x = 0 := by
    rw [metric_symm h hr,metric_kernel h hr,zero_dotProduct]
  rw [covΓ,project_eq (dot_flip hb),dot_flip hc,dot_flip hd,
    zero_smul,zero_smul,add_zero,add_zero,dotProduct_add,dotProduct_smul,hn,smul_zero]
  linarith only [hi]

lemma Γ_product (F : Dyad x (metric X r (pt x)) u v) (b c d e : V3) :
    metric X r (pt x) (Γ X r (pt x) b c) ⬝ᵥ Γ X r (pt x) d e =
      koszul (metric X r) b c u (pt x) * koszul (metric X r) d e u (pt x) +
      koszul (metric X r) b c v (pt x) * koszul (metric X r) d e v (pt x) := by
  conv_lhs => rw [F.expand (Γ_tan h hr x b c)]
  rw [map_add,map_smul,map_smul,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,Γ_lower h hr,Γ_lower h hr,Γ_lower h hr,Γ_lower h hr]

lemma koszul_symm (x : Sph) (b c d : V3) :
    koszul (metric X r) b c d (pt x) = koszul (metric X r) c b d (pt x) := by
  rw [← Γ_lower h hr,← Γ_lower h hr,Γ_symm h hr x b c]

lemma R_sectional (F : Dyad x (metric X r (pt x)) u v) :
    R X r (pt x) u v v ⬝ᵥ metric X r (pt x) u =
      v ⬝ᵥ v + (ddQ (metric X r) (pt x) u v v u -
        (ddQ (metric X r) (pt x) u u v v + ddQ (metric X r) (pt x) v v u u) / 2) +
        pairTerm (metric X r) (pt x) u v := by
  have h₁ := Γ_lower_diff h hr F.hu F.hv F.hv F.hu
  have h₂ := Γ_lower_diff h hr F.hv F.hv F.hu F.hu
  rw [koszul_diff (metric_angular h hr).smooth,Γ_product h hr F] at h₁ h₂
  rw [dotProduct_comm,R,project_eq (dot_flip F.hu),project_eq (dot_flip F.hv)]
  simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,F.huu,F.huv,smul_eq_mul,
    pairTerm,lowerTerm]
  rw [koszul_symm h hr x u v u,koszul_symm h hr x u v v]
  linear_combination h₁ - h₂

include Y

theorem angular_curvature (F : Dyad x (metric X r (pt x)) u v) :
    X.curvature r x = curvature (metric X r) (pt x) u v := by
  have F' : Dyad x (metric X r (pt x)) v u :=
    ⟨F.kernel,F.symmetric,F.hv,F.hu,F.hvv,F.huu,F.huv⟩
  rw [half_scalar Y h hr F,R_sectional h hr F,R_sectional h hr F']
  unfold curvature principal pairTerm lowerTerm
  ring

theorem chart_curvature (F : Dyad x (metric X r (pt x)) u v) :
    X.curvature r x = Surface.gauss (metric X r) (pt x) u v :=
  (angular_curvature Y h hr F).trans ((metric_angular h hr).brioschi F).symm

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
