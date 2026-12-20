module

public import NullPenrose.Restart.CornerActualLegAffine

/-!
# Graph transformation of the connection one-form
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

variable {g : Spacetime → Mat} {p : Spacetime} {b κ : Plane → ℝ}
    {z : Parameters} {x : Plane}

/-- Angular connection of the old foliation, evaluated on a screen vector. -/
def connectionForm (H : Index → Mat) (w : Plane) : ℝ :=
  ∑ i ∈ screen 1 0, embed w i * (H 1 0 i / 2)

/-- First null second form of the old foliation. The second input is
given covariantly and raised by the screen metric. -/
def shape (G : Mat) (H : Index → Mat) (w : Plane) (k : Plane →L[ℝ] ℝ) : ℝ :=
  ∑ i ∈ screen 1 0, embed w i * ∑ l ∈ screen 1 0, sharp G k l * (H 0 l i / 2)

theorem transport_pair (hr : Gauge.Regular g p) (w : Spacetime) (i j : Index) :
    pair (g p) w (transport g p (e i) (e j)) =
      ∑ k, w k * ((pdM g p i k j + pdM g p j k i - pdM g p k i j) / 2) := by
  have he : g p * (g p)⁻¹ = 1 := hr.inv.self_of_nhds
  rw [transport_basis hr,RadialChart.pair,mulVec_mulVec,he,one_mulVec]
  rfl

theorem transverse_pair (hr : Gauge.Regular g p)
    (h : BlockJet 1 0 (g p) (pdM g p))
    (k : Plane →L[ℝ] ℝ) (i : Index) (hi : i ∈ screen 1 0) :
    pair (g p) (unscaled (g p) k) (transport g p (e i) (e 0)) =
      -(pdM g p 1 0 i / 2) +
      ∑ l ∈ screen 1 0, sharp (g p) k l * (pdM g p 0 l i / 2) := by
  have hu := unscaled_normalized h.toNullBlock k
  rw [Normal.pair_symm h.symm,generator h.toNullBlock,neg_inj] at hu
  have hf (l : Index) : pdM g p i l 0 = 0 :=
    ((h.symmetric i).apply 0 l).trans (h.along_v i (mem_screen.mp hi).1 l)
  rw [transport_pair hr,GaugeData.Leg.split h.distinct,hu,hf,hf,
    h.along_u 0 (by decide),h.along_v 0 (by decide),(h.symmetric 0).apply 0 i,h.along_v 0 (by decide),
    (h.symmetric 1).apply 0 i]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun l hl => ?_
  have hu : unscaled (g p) k l = sharp (g p) k l := by
    simp [unscaled,e,(mem_screen.mp hl).1,(mem_screen.mp hl).2]
  rw [hu,hf,(h.symmetric l).apply 0 i,h.along_v l (mem_screen.mp hl).1,zero_add,sub_zero]

theorem transport_expansion (g : Spacetime → Mat) (p u v w : Spacetime) :
    pair (g p) u (transport g p v w) =
      ∑ i, v i * pair (g p) u (transport g p (e i) w) := by
  have he : transport g p v w = ∑ i, v i • transport g p (e i) w := by
    funext j
    simp [transport_apply,e,Pi.single_apply,ite_mul,Finset.sum_apply]
  rw [he,RadialChart.pair,Matrix.mulVec_sum,dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => pair_right _ _ _

theorem embedded_pair (hr : Gauge.Regular g p)
    (h : BlockJet 1 0 (g p) (pdM g p)) (k : Plane →L[ℝ] ℝ) (w : Plane) :
    pair (g p) (unscaled (g p) k) (transport g p (embed w) (e 0)) =
      -connectionForm (pdM g p) w + shape (g p) (pdM g p) w k := by
  rw [transport_expansion,GaugeData.Leg.split h.distinct]
  simp only [show embed w 0 = 0 by rfl,show embed w 1 = 0 by rfl,
    zero_mul,zero_add,connectionForm,shape,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [transverse_pair hr h k i hi,mul_add,mul_neg]

theorem graph_pair (hr : Gauge.Regular g p) (h : BlockJet 1 0 (g p) (pdM g p))
    (ha : pdM g p 1 0 0 = 0) (k : Plane →L[ℝ] ℝ) (w : Plane) {c : ℝ} (hc : 0 < c)
    (a : ℝ) :
    pair (g p) (normal (g p) k c)
      ((-a) • e 0 + transport g p (graphTangent k w) ((-c) • e 0)) =
      -connectionForm (pdM g p) w + shape (g p) (pdM g p) w k - a / c := by
  rw [normal,pair_left,graphTangent,transport_smul_right,transport_add_left,
    transport_smul_left,transport_zero hr h ha,smul_zero,add_zero,
    Normal.pair_add,unscaled_normalized h.toNullBlock,embedded_pair hr h]
  field_simp
  ring

theorem tangent_variation (g : Spacetime → Mat)
    (hb : ContDiffAt ℝ ∞ b z.2) (hk : ContDiffAt ℝ ∞ κ z.2) (w : Plane) :
    fderiv ℝ (leg g b κ).tangent z (0,w) = (-fderiv ℝ κ z.2 w) • e 0 := by
  have hu := (point_smooth hb hk).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have he : (leg g b κ).tangent =ᶠ[𝓝 z] fun y => (-κ y.2) • e 0 :=
    (hu.eventually (by simp)).mono fun _ hy => tangent_of_diff (hy.differentiableAt (by simp))
  rw [he.fderiv_eq]
  have h₁ := (hk.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  rw [show fderiv ℝ (fun y : Parameters => (-κ y.2) • e 0) z = _ from
    (h₁.neg.smul_const (e 0)).fderiv]
  rfl

theorem slope_zero (hb : ContDiffAt ℝ ∞ b x) (hk : ContDiffAt ℝ ∞ κ x) :
    slope b κ (0,x) = fderiv ℝ b x := by
  ext w
  rw [slope_eq (z := (0,x)) hb hk]
  simp

/-- The torsion convention is the pairing with the derivative of the
generator, hence the negative of the connection one-form. -/
theorem torsion (hb : ContDiffAt ℝ ∞ b x) (hk : ContDiffAt ℝ ∞ κ x) (hc : 0 < κ x)
    (hr : Gauge.Regular g (point b κ (0,x)))
    (h : BlockJet 1 0 (g (point b κ (0,x))) (pdM g (point b κ (0,x))))
    (ha : pdM g (point b κ (0,x)) 1 0 0 = 0) (w : Plane) :
    (leg g b κ).torsion g x w =
      -connectionForm (pdM g (point b κ (0,x))) w +
        shape (g (point b κ (0,x))) (pdM g (point b κ (0,x))) w (fderiv ℝ b x) -
        fderiv ℝ κ x w / κ x := by
  rw [LegJet.torsion,tangent_variation _ (z := (0,x)) hb hk,
    angular (z := (0,x)) hb hk,tangent (z := (0,x)) hb hk]
  simp only [leg,slope_zero hb hk]
  exact graph_pair hr h ha _ _ hc _


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
