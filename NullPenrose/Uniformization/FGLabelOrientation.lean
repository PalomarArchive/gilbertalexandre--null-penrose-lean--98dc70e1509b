module

public import NullPenrose.Uniformization.FGGeneratorLabels

/-!
# Orientation of the physical generator labels

A tangent map augmented by the transported unit normal is invertible.
Its determinant stays positive along the entire null flow, since it starts
at the identity. The Lorentz action has positive determinant by its lifted
orthonormal frames. These signs determine the area factor of every cut.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open NullPenrose.SphereGreenOperator
open NullPenrose.Uniformization.Bondi.AngularMeasure

namespace AngularFlow


open Matrix

lemma oriented_triple (u v w : V3) : triple u v w = (u ⨯₃ v) ⬝ᵥ w := by
  rw [dotProduct_comm,← show triple w u v = w ⬝ᵥ (u ⨯₃ v) from rfl]
  simp only [triple_apply]
  ring

namespace Diffeo

lemma jacobian_comp (f g : Diffeo) (x : Sph) : (f.comp g).jacobian (pt x) =
    f.jacobian (pt (g.φ x)) * g.jacobian (pt x) := by
  simp only [jacobian,frame_comp,ContinuousLinearMap.det,ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]

lemma jacobian_cancel (f : Diffeo) (x : Sph) :
    f.jacobian (pt (f.φ.symm x)) * f.symm.jacobian (pt x) = 1 := by
  change f.jacobian (pt (f.symm.φ x)) * _ = _
  rw [← jacobian_comp, jacobian, frame_congr (g := identity) (fun y => f.φ.apply_symm_apply y)]
  exact jacobian_identity _

lemma jacobian_ne (f : Diffeo) (x : Sph) : f.jacobian (pt x) ≠ 0 := by
  have h := f.jacobian_cancel (f.φ x)
  rw [Homeomorph.symm_apply_apply] at h
  exact left_ne_zero_of_mul_eq_one h

def Oriented (f : Diffeo) := ∀ x : Sph, 0 < f.jacobian (pt x)

lemma Oriented.symm {f : Diffeo} (hf : f.Oriented) : f.symm.Oriented := by
  intro x
  exact pos_of_mul_pos_right ((f.jacobian_cancel x).symm ▸ zero_lt_one :
    0 < f.jacobian (pt (f.φ.symm x)) * f.symm.jacobian (pt x)) (hf _).le

lemma Oriented.comp {f g : Diffeo} (hf : f.Oriented) (hg : g.Oriented) :
    (f.comp g).Oriented := fun x => (jacobian_comp f g x).symm ▸ mul_pos (hf _) (hg _)

end Diffeo
end AngularFlow

open AngularFlow NullPenrose.ShearedFit NullPenrose.Characteristic

namespace Data

lemma Atlas.Coordinates.oriented {A : Data} {B : A.Atlas} {t : ℝ}
    (C : B.Coordinates t) : C.diffeo.Oriented := by
  intro x
  obtain ⟨u,v,h⟩ := CK.frame_at (pt_dot_self x)
  rw [Diffeo.jacobian_apply _ x h]
  exact C.hF.positive _ _ _ h

lemma GeneratorFlow.oriented {A : Data} (G : A.GeneratorFlow 1) (t : ℝ) :
    (G.backward t).Oriented := by
  intro x
  let J (s : ℝ) := (G.backward s).jacobian (pt x)
  have h : Continuous J := by
    simp only [J,Diffeo.jacobian,G.backward_frame]
    exact Diffeo.det_smooth.continuous.comp
      (G.transportFrame_regular.continuous.comp (continuous_id.prodMk continuous_const))
  have h₀ : J 0 = 1 := by
    rw [show J 0 = ((G.backward 0).frame (pt x)).det from rfl,
      Diffeo.frame_congr G.backward_zero]
    exact Diffeo.jacobian_identity _
  by_contra! hnon
  obtain ⟨s,hs⟩ := intermediate_value_univ t 0 h
    (show (0:ℝ) ∈ Icc (J t) (J 0) from ⟨hnon,h₀.symm ▸ zero_le_one⟩)
  exact (G.backward s).jacobian_ne x hs

end Data

namespace Rest

lemma celestial_oriented (O : Observer) : (celestial O).Oriented := by
  intro x
  obtain ⟨u,v,h⟩ := CK.frame_at (pt_dot_self x)
  have h' := Lift.frame O.unit O.t h
  have ht : triple (O.U (pt x) u) (O.U (pt x) v) (O.y (pt x)) = 1 := by
    rw [oriented_triple]
    exact h'.hx ▸ h'.hxx
  change triple (Lift.U O.v O.t _ _) (Lift.U O.v O.t _ _) _ = _ at ht
  rw [Lift.tangential O.unit _ (pt_dot_self x) h.hux,
    Lift.tangential O.unit _ (pt_dot_self x) h.hvx,triple_smul_left,triple_smul_mid] at ht
  rw [Diffeo.jacobian_apply _ x h]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right
    (ht.symm ▸ zero_lt_one : (0:ℝ) < _ * (_ * _)) (O.fpos _).le) (O.fpos _).le

theorem Exhaustion.labels_oriented {A : Data} {B : A.Atlas} {a : ℝ}
    (D : Exhaustion B a) (O : Observer) (G : A.GeneratorFlow 1) (n : ℕ) :
    (D.labels O G n).Oriented :=
  (celestial_oriented O).comp ((G.oriented _).comp
    ((D.chart n).oriented.symm.comp (celestial_oriented O).symm))

end Rest

end NullPenrose.Uniformization.FG
end
