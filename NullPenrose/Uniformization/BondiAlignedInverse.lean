module

public import NullPenrose.Uniformization.BondiConformalPullback
public import NullPenrose.Uniformization.BondiSmoothOrder
public import NullPenrose.Uniformization.SobolevBondi

/-!
# Smooth inverse coordinates for an aligned Bondi cut

Every aligned Sobolev uniformization of a smooth luminosity sphere
admits a six-times continuously differentiable inverse on the sky.
Its differential pulls the original angular metric back to precisely
the prescribed conformal factor.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Luminosity

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open scoped ContDiff ENNReal

namespace Fields

structure SkyInverse (F : V3 → V3) where
  val : V3 → V3
  smooth : ContDiff ℝ 6 val
  bijective : BijOn val S2 S2
  left : LeftInvOn val F S2
  right : RightInvOn val F S2

variable {X : Fields} {p : Ex} {d r : ℝ} {F : V3 → V3} {ρ : Sph → ℝ}
    (H : X.AlignedCut p d r ρ F)

def angularMetric (X : Fields) (r : ℝ) (v : V3) : End3 :=
  Rest.Smooth.matrix (fun i j => (X.g i j).val (r,v))

lemma angularMetric_smooth (X : Fields) (r : ℝ) : ContDiff ℝ ∞ (angularMetric X r) :=
  Rest.Smooth.matrix.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    (X.g i j).regular r)

include H in
theorem AlignedCut.inverse_exists : Nonempty (SkyInverse F) := by
  have hm : Global.ConformalSky.Pullback (angularMetric X r) F ρ :=
    ⟨H.diffeo,H.positive,H.pullback⟩
  obtain ⟨G,hg,hb,hl,hr⟩ := hm.inverse (k := 4) (by decide)
    ((angularMetric_smooth X r).of_le (by simp))
  exact ⟨⟨G,hg,hb,hl,hr⟩⟩

namespace SkyInverse

variable (G : SkyInverse F) {x : Sph} {z u : V3}

lemma tangent (hz : z ∈ S2) (hu : u ⬝ᵥ z = 0) :
    fderiv ℝ G.val z u ⬝ᵥ G.val z = 0 :=
  Global.tangent_change (G.smooth.of_le (by norm_num)) G.bijective.mapsTo hz hu

lemma at_point (hz : z ∈ S2) : ∃ x : Sph, G.val z = pt x := by
  obtain ⟨x,hx⟩ := point_of_unit (G.bijective.mapsTo hz)
  exact ⟨x,hx.symm⟩

lemma right_derivative (hF : PositiveDiffeo F)
    (hz : z ∈ S2) (hu : u ⬝ᵥ z = 0) :
    fderiv ℝ F (G.val z) (fderiv ℝ G.val z u) = u := by
  obtain ⟨y,rfl⟩ := point_of_unit hz
  obtain ⟨x,hx⟩ := G.at_point hz
  have hg := G.smooth.differentiable (by norm_num) (pt y)
  have hf : DifferentiableAt ℝ F (G.val (pt y)) := by
    rw [hx]
    exact (hF.smooth x).differentiableAt one_ne_zero
  have he := Rest.tangent_congr (F := F ∘ G.val) (G := id) (x := y)
    (fun w => G.right (pt_dot_self w)) (hf.comp _ hg) differentiableAt_id hu
  rw [fderiv_comp _ hf hg,fderiv_id] at he
  exact he

lemma left_derivative (hF : PositiveDiffeo F) (hu : pt x ⬝ᵥ u = 0) :
    fderiv ℝ G.val (F (pt x)) (fderiv ℝ F (pt x) u) = u := by
  have hf := (hF.smooth x).differentiableAt one_ne_zero
  have hg := G.smooth.differentiable (by norm_num) (F (pt x))
  have he := Rest.tangent_congr (F := G.val ∘ F) (G := id) (x := x)
    (fun w => G.left (pt_dot_self w)) (hg.comp _ hf) differentiableAt_id
    ((dotProduct_comm _ _).trans hu)
  rw [fderiv_comp _ hg hf,fderiv_id] at he
  exact he

include H in
lemma metric (hz : z ∈ S2) (hx : G.val z = pt x) {v : V3}
    (hu : u ⬝ᵥ z = 0) (hv : v ⬝ᵥ z = 0) :
    (∑ i, (∑ j, (X.g j i).atPoint r x * fderiv ℝ G.val z u j) * fderiv ℝ G.val z v i) =
      ρ x ^ 2 * (u ⬝ᵥ v) := by
  have ht (w : V3) (hw : w ⬝ᵥ z = 0) : pt x ⬝ᵥ fderiv ℝ G.val z w = 0 := by
    rw [← hx,dotProduct_comm]
    exact G.tangent hz hw
  rw [H.pullback x _ _ (ht u hu) (ht v hv),← hx,G.right_derivative H.diffeo hz hu,
    G.right_derivative H.diffeo hz hv]

end SkyInverse

end Fields

end NullPenrose.Uniformization.Bondi.Luminosity
end
