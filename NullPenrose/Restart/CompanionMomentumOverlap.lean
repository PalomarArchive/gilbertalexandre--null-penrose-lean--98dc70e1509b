module

public import NullPenrose.Restart.CompanionCurvatureOverlap

/-!
# Density-valued covectors and the angular momentum constraint
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)

namespace Companion


open LongLeg (radial_axes)

def Momentum (a b : Bool → Coord → ℝ) :=
  ∀ ⦃i j p⦄, p ∈ Stereo.domain i j →
    let J := jacMat (Φ i j) p
    let q := Φ i j p
    a i p = factor i j p * (J 2 2 * a j q + J 3 2 * b j q) ∧
    b i p = factor i j p * (J 2 3 * a j q + J 3 3 * b j q)

lemma Momentum.integrated {a b : Bool → Coord → ℝ} (ha : Momentum a b)
    (hs : ∀ i, ContDiff ℝ ∞ (a i)) (ht : ∀ i, ContDiff ℝ ∞ (b i)) :
    Momentum (fun i => primitive (a i)) (fun i => primitive (b i)) := by
  intro i j p h
  dsimp only
  constructor
  · rw [mul_add,← mul_assoc,← mul_assoc (factor i j p)]
    apply primitive_linear (hs j) (ht j) _ _ _ _ (radial_axes.param i j p).symm
    intro t
    rw [(ha (radial_axes.update_domain h t)).1,radial_axes.update_Φ,radial_axes.update_jac h,
      factor_update]
    ring
  · rw [mul_add,← mul_assoc,← mul_assoc (factor i j p)]
    apply primitive_linear (hs j) (ht j) _ _ _ _ (radial_axes.param i j p).symm
    intro t
    rw [(ha (radial_axes.update_domain h t)).2,radial_axes.update_Φ,radial_axes.update_jac h,
      factor_update]
    ring

namespace Seed.Matched
variable {C : Bool → Seed} (H : Matched C)
include H


lemma momentum : Momentum (fun i => (C i).xSource) (fun i => (C i).ySource) := by
  intro i j p h
  obtain ⟨he,hf⟩ := H.magnetic.rotate H.rad h
  obtain ⟨hx,hy⟩ := H.gradient h
  dsimp only [xSource,ySource]
  simp only [he,sub_eq_add_neg,hf]
  simp only [hx,hy,H.area h,H.electric h,(H.rad h).1,(H.rad h).2]
  constructor <;> ring

theorem shift : Covector (fun i => (C i).x) (fun i => (C i).y) := by
  have hi := H.momentum.integrated (fun i => (C i).smooth_xSource) (fun i => (C i).smooth_ySource)
  intro i j p h
  simp only [x,y,(hi h).1,(hi h).2,H.area h,mul_div_mul_left _ _ (factor_pos i j p).ne']
  constructor <;> ring

end Seed.Matched
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
