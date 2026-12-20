module

public import NullPenrose.Uniformization.SachsGraphAngular

/-!
# Hemisphere coordinates and the round second jet

At the chart centre the covariant first derivative equals the
coordinate derivative. Two terms from the acceleration of the
hemisphere parametrization remain at second order. They use the
round dot product even for frames orthonormal in another metric.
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

open NullPenrose.ShearedFit.Horizon
open Collar (foot atH horizontal Tan proj)

namespace Angular

variable {q : V3 → End3} (H : Angular q)
variable {x : Sph} {a b c e : V3}

include H

lemma raw_normal (x : Sph) {a : V3} (ha : a ⬝ᵥ pt x = 0) (c : V3) :
    H.raw.d (horizontal (pt x)) (horizontal a) (horizontal (pt x)) (horizontal c) =
      -(q (pt x) a ⬝ᵥ c) := by
  rw [← H.raw_metric]
  exact H.raw.d_normal (y := horizontal (pt x)) (b := horizontal a) (pt_dot_self x) ha _

lemma projected (x : Sph) (a b c : V3) :
    H.raw.projected (horizontal a) (horizontal b) (horizontal c) (0,pt x) =
      dQ q a b c (pt x) := by
  let y := pt x
  have ht : project y a ⬝ᵥ pt x = 0 := dot_flip (project_tan x a)
  have hp (b : V3) : Horizon.field (horizontal b) (0,y) = horizontal (project y b) := by
    simp only [Horizon.field,proj,horizontal,tproj,project_apply,dotProduct_comm y b]
  have h₀ (b : V3) : q y (project y b) = q y b := by
    simp only [project_apply,map_sub,map_smul,show q y y = 0 from H.normal x,smul_zero,sub_zero]
  have hn (b : V3) : H.raw.d (horizontal y) (horizontal (project y a))
      (horizontal y) (horizontal b) = -(q y a ⬝ᵥ b) := by
    rw [H.raw_normal x ht,h₀]
  have hn' : H.raw.d (horizontal y) (horizontal (project y a))
      (horizontal b) (horizontal y) = -(q y b ⬝ᵥ a) := by
    rw [H.raw.d_symm,hn,H.symm]
  have h₁ : H.raw.d (horizontal y) (horizontal (project y a))
      (horizontal (project y b)) (horizontal (project y c)) =
      H.raw.d (horizontal y) (horizontal (project y a)) (horizontal b) (horizontal c) -
      (y ⬝ᵥ b) * H.raw.d (horizontal y) (horizontal (project y a))
        (horizontal y) (horizontal (project y c)) -
      (y ⬝ᵥ c) * H.raw.d (horizontal y) (horizontal (project y a))
        (horizontal b) (horizontal y) := by
    have he (b : V3) : horizontal (project y b) =
        horizontal b - (y ⬝ᵥ b) • horizontal y := by simp [horizontal,project_apply]
    rw [he b, he c]
    simp only [Raw.d,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    ring
  change H.raw.projected (horizontal a) (horizontal b) (horizontal c) (0,y) = _
  rw [Raw.projected,hp,hp,hp]
  change H.raw.d (horizontal y) _ _ _ = _
  have hd : q y a ⬝ᵥ project y c = q y a ⬝ᵥ c := by
    rw [H.symm,h₀,H.symm]
  rw [h₁,hn,hn',hd,H.raw_first x ht]
  unfold dQ y
  ring

lemma first {a b c : V3} (ha : a ⬝ᵥ pt x = 0) (hb : b ⬝ᵥ pt x = 0)
    (hc : c ⬝ᵥ pt x = 0) :
    H.raw.D (horizontal (pt x)) (horizontal a) (horizontal b) (horizontal c) =
      dQ q a b c (pt x) := by
  rw [H.raw.first_coordinate (y := horizontal (pt x)) (pt_dot_self x),H.raw_first x ha,dQ_tan q ha hb hc]

lemma second {a b c e : V3} (ha : a ⬝ᵥ pt x = 0) (hb : b ⬝ᵥ pt x = 0)
    (hc : c ⬝ᵥ pt x = 0) (he : e ⬝ᵥ pt x = 0) :
    H.raw.D2 (horizontal (pt x)) (horizontal a) (horizontal b) (horizontal c) (horizontal e) =
      ddQ q (pt x) a b c e + (b ⬝ᵥ c) * (q (pt x) a ⬝ᵥ e) +
        (b ⬝ᵥ e) * (q (pt x) a ⬝ᵥ c) := by
  let G := H.raw.projected (horizontal b) (horizontal c) (horizontal e)
  have hg : ContDiff ℝ 1 G := H.raw.projected_C1 _ _ _
  have hd := tangent_congr (F := fun y => G (0,y)) (G := dQ q b c e)
    (fun z => H.projected z b c e)
    ((hg.comp (f := fun y => ((0:ℝ),y)) (contDiff_const.prodMk contDiff_id)).differentiable
      one_ne_zero _) ((dQ_smooth H.smooth b c e).differentiable one_ne_zero _) ha
  rw [fderiv_slice (hg.differentiable one_ne_zero _)] at hd
  have hp := H.raw.projected_diff (0,pt x) (horizontal a)
    (b := horizontal b) (c := horizontal c) (e := horizontal e) hb hc he rfl
  change fderiv ℝ G (0,pt x) (0,a) = _ at hp
  rw [hd] at hp
  rw [H.raw.second_coordinate (y := horizontal (pt x)) (a := horizontal a) (b := horizontal b)
    (pt_dot_self x) ha hb,ddQ,hp]
  change _ = H.raw.G (horizontal (pt x)) _ _ _ _ -
    (a ⬝ᵥ c) * H.raw.d (horizontal (pt x)) (horizontal b) (horizontal (pt x)) (horizontal e) -
    (a ⬝ᵥ e) * H.raw.d (horizontal (pt x)) (horizontal b) (horizontal c) (horizontal (pt x)) + _ + _
  rw [H.raw.d_symm _ _ (horizontal c) (horizontal (pt x)),
    H.raw_normal x hb,H.raw_normal x hb]
  simp only [Gaussian.inner, H.raw_metric]
  simp only [horizontal]
  ring

lemma D_symm (x : Sph) (a b c : V3) :
    dQ q a b c (pt x) = dQ q a c b (pt x) := by
  rw [← H.projected,← H.projected,Raw.projected,Raw.projected,H.raw.d_symm]

lemma dd_symm {x : Sph} {a : V3} (ha : a ⬝ᵥ pt x = 0) (b c e : V3) :
    ddQ q (pt x) a b c e = ddQ q (pt x) a b e c :=
  tangent_congr (fun y => H.D_symm y b c e)
    ((dQ_smooth H.smooth b c e).differentiable one_ne_zero _)
    ((dQ_smooth H.smooth b e c).differentiable one_ne_zero _) ha

end Angular

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
