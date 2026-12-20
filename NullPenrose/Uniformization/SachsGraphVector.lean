module

public import NullPenrose.Uniformization.SachsGraphPressureRate

/-!
# Transformation of the normal connection

After lowering with the normalized graph metric, the affine normal
connection is the sum of the luminosity connection, a multiple of
the height gradient and the logarithmic speed gradient, minus the
shear acting on the height.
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

lemma tangent_ext {x : Sph} {a b : V3} (ha : a ⬝ᵥ pt x = 0) (hb : b ⬝ᵥ pt x = 0)
    (he : ∀ c, c ⬝ᵥ pt x = 0 → a ⬝ᵥ c = b ⬝ᵥ c) : a = b := by
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  conv_lhs => rw [F.decomp a]
  conv_rhs => rw [F.decomp b]
  rw [ha,hb,he u F.hux,he v F.hvx]

variable {X : Fields} {p : Ex} {a s : ℝ} {D : Gauge} {O : Observer} {x : Sph}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)
    (hd : SkyFamily.Covers D O a) (hs : 0 ≤ s)

include hs

lemma normal_pair (D : Gauge) (O : Observer) {c : V3} (hc : c ⬝ᵥ pt x = 0) :
    D.connection O (Y.expansion h.solves) s (pt x) ⬝ᵥ c =
      let f := D.tilted O s
      let r := f (pt x)
      w X r (pt x) ⬝ᵥ c + drift X r (pt x) * (tgrad f (pt x) ⬝ᵥ c) -
        (tgrad f (pt x) ⬝ᵥ strain X r (pt x) c) + β D O s (pt x) ⬝ᵥ c := by
  have hp := (D.tilted_positive O hs (pt x)).ne'
  rw [D.connection_pair O (Y.expansion h.solves) s hc,slope D O hs]
  dsimp only [drift]
  rw [smul_inv_smul₀ hp,beta_pair D O hs hc,Expansion.shape,dotProduct_add,
    dotProduct_smul,smul_eq_mul]
  change w X (D.tilted O s (pt x)) (pt x) ⬝ᵥ c + X.kappa (D.tilted O s (pt x)) (pt x) *
      (tgrad (D.tilted O s) (pt x) ⬝ᵥ c) - ((D.tilted O s (pt x))⁻¹ *
        (tgrad (D.tilted O s) (pt x) ⬝ᵥ c) + tgrad (D.tilted O s) (pt x) ⬝ᵥ
        strain X (D.tilted O s (pt x)) (pt x) c) - (O.b (pt x) ⬝ᵥ c) -
      fderiv ℝ (D.logLapse s) (pt x) c = _
  ring

include Y h hd

lemma flow_lower (x : Sph) (c : V3) :
    metric X (D.tilted O s (pt x)) (pt x) (flow X (D.tilted O s) (pt x)) ⬝ᵥ c =
      tgrad (D.tilted O s) (pt x) ⬝ᵥ strain X (D.tilted O s (pt x)) (pt x) c := by
  rw [flow,metric_symm h (hd.above hs x),strain_symm Y h (hd.above hs x),
    grad_lower Y h hd hs x]

lemma normal_lower (x : Sph) :
    D.connection O (Y.expansion h.solves) s (pt x) =
      let f := D.tilted O s
      let r := f (pt x)
      w X r (pt x) + drift X r (pt x) • tgrad f (pt x) -
        metric X r (pt x) (flow X f (pt x)) + β D O s (pt x) := by
  dsimp only
  refine tangent_ext (D.connection_tan O (Y.expansion h.solves) s x) ?_ (fun c hc => ?_)
  · rw [add_dotProduct,sub_dotProduct,add_dotProduct,smul_dotProduct,
      w_tangent h (hd.above hs x),tgrad_tan _ _ (pt_dot_self x),beta_tan,
      metric_symm h (hd.above hs x),metric_kernel h (hd.above hs x),
      zero_dotProduct,smul_zero,add_zero,add_zero,sub_zero]
  rw [normal_pair Y h hs D O hc,add_dotProduct,sub_dotProduct,add_dotProduct,
    smul_dotProduct,smul_eq_mul,flow_lower Y h hd hs x]

lemma vector_lower (x : Sph) :
    metric X (D.tilted O s (pt x)) (pt x) (D.vector O (Y.expansion h.solves) s (pt x)) =
      D.connection O (Y.expansion h.solves) s (pt x) :=
  (h.geometry Y x (hd.above hs x)).inverse (D.connection_tan O (Y.expansion h.solves) s x)

theorem vector_eq (x : Sph) :
    D.vector O (Y.expansion h.solves) s (pt x) =
      let f := D.tilted O s
      let r := f (pt x)
      W X r (pt x) + drift X r (pt x) • grad X f (pt x) -
        flow X f (pt x) + Z X D O s (pt x) := by
  dsimp only
  refine metric_ext Y h (hd.above hs x)
    (D.vector_tan O (Y.expansion h.solves) (h.normalized Y hd hs) x) ?_ ?_
  · rw [add_dotProduct,sub_dotProduct,add_dotProduct,smul_dotProduct,
      W_tangent Y h (hd.above hs x),grad_tan Y h hd hs,flow_tan Y h hd hs,
      Z_tan Y h hd hs,smul_zero,add_zero,add_zero,sub_zero]
  rw [vector_lower Y h hd hs x,map_add,map_sub,map_add,map_smul,W_lower Y h (hd.above hs x),
    grad_lower Y h hd hs,Z_lower Y h hd hs,normal_lower Y h hd hs x]

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
