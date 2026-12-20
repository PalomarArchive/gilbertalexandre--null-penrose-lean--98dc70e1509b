module

public import NullPenrose.Uniformization.BondiAboveMeasured

/-!
# Matching a canonical continuation to the prescribed far fields

A smooth transition is placed above every initial radius. On the sky,
both sets of profiles are equal throughout the transition region,
while all ambient derivatives at infinity retain their original values.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity

namespace Coeff

open Real

def blend (b : ℝ) (X Y : Coeff) : Coeff where
  val z := smoothTransition (z.1 - b) * X.val z + (1 - smoothTransition (z.1 - b)) * Y.val z
  smooth := by
    have h : ContDiff ℝ ∞ (fun z : Base3 => smoothTransition (z.1 - b)) :=
      smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)
    exact (h.mul X.smooth).add ((contDiff_const.sub h).mul Y.smooth)

lemma blend_low (b : ℝ) (X Y : Coeff) (z : Base3) (hz : z.1 ≤ b ∨ X.val z = Y.val z) :
    (blend b X Y).val z = Y.val z := by
  rcases hz with h | h
  · simp [blend,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
  dsimp only [blend]
  rw [h]
  ring

lemma blend_high (b : ℝ) (X Y : Coeff) (z : Base3) (hz : b+1 ≤ z.1) :
    (blend b X Y).val z = X.val z := by
  simp [blend,smoothTransition.one_of_one_le (by linarith : 1 ≤ z.1-b)]

end Coeff

namespace Fields

def blend (b : ℝ) (X Y : Fields) : Fields where
  g := Y.g
  w := fun i => Coeff.blend b (X.w i) (Y.w i)
  pressure := Coeff.blend b X.pressure Y.pressure
  j := Coeff.blend b X.j Y.j
  e := Coeff.blend b X.e Y.e
  J := fun i => Coeff.blend b (X.J i) (Y.J i)

variable {C : Cut} {X Y : Fields} {b : ℝ}

lemma blend_low (h : ∀ (t : ℝ) (x : Sph), C.radius (pt x) ≤ t → X.Same Y (t,pt x))
    (hb : ∀ x : Sph, C.radius (pt x) ≤ b) (t : ℝ) (x : Sph) :
    (blend b X Y).Same Y (t,pt x) := by
  have H (A B : Coeff) (he : X.Same Y (t,pt x) → A.val (t,pt x) = B.val (t,pt x)) :
      (Coeff.blend b A B).val (t,pt x) = B.val (t,pt x) := by
    apply Coeff.blend_low
    exact or_iff_not_imp_left.mpr fun ht => he (h t x ((hb x).trans (le_of_not_ge ht)))
  exact ⟨fun _ _ => rfl,fun i => H (X.w i) (Y.w i) (fun e => e.connection i),
    H X.pressure Y.pressure Same.pressure,H X.j Y.j Same.outgoing,H X.e Y.e Same.incoming,
    fun i => H (X.J i) (Y.J i) (fun e => e.mixed i)⟩

lemma blend_high {z : Base3} (hz : b+1 ≤ z.1)
    (hg : ∀ i j, (X.g i j).val z = (Y.g i j).val z) : X.Same (blend b X Y) z :=
  ⟨hg,fun _ => (Coeff.blend_high b _ _ z hz).symm,(Coeff.blend_high b _ _ z hz).symm,
    (Coeff.blend_high b _ _ z hz).symm,(Coeff.blend_high b _ _ z hz).symm,
    fun _ => (Coeff.blend_high b _ _ z hz).symm⟩

end Fields

end Luminosity

end NullPenrose.Uniformization.Bondi
end
