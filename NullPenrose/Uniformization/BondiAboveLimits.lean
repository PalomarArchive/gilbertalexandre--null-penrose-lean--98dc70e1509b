module

public import NullPenrose.Uniformization.BondiAboveFalloff

/-!
# Agreement of the limiting measurements

The extension changes neither the class of aligned families nor the
limit of any of the physical charges. In fact the defining integrals
agree on an entire common exterior.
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

namespace Luminosity.Fields.MatchesAbove

variable {X Y : Fields} {C : Cut} (h : X.MatchesAbove Y C)
include h

theorem far_fields : ∀ᶠ t in atTop, ∀ y : V3, X.Same Y (t,y) := by
  obtain ⟨b,hb⟩ := h.far
  filter_upwards [eventually_ge_atTop b] with t ht
  exact fun _ => hb _ ht

lemma z : (fun r => X.z.atPoint r) =ᶠ[atTop] fun r => Y.z.atPoint r := by
  filter_upwards [h.far_fields] with r hr
  funext x
  exact congrArg (fun v => r^2 * v + r) (hr (pt x)).pressure

lemma normalized : X.normalized =ᶠ[atTop] Y.normalized := by
  filter_upwards [h.z] with t ht
  rw [Fields.normalized,Fields.normalized,ht]

lemma aspect (τ : ℝ) : X.aspect τ =ᶠ[atTop] Y.aspect τ := by
  filter_upwards [h.far_fields,h.z] with t ht hz
  have hg : X.g.atRadius t = Y.g.atRadius t := funext fun i => funext fun j =>
    funext fun y => (ht y).metric i j
  have hw : X.w.atRadius t = Y.w.atRadius t :=
    funext fun i => funext fun y => (ht y).connection i
  have hw' (i : Idx) (x : Sph) : (X.w i).atPoint t x = (Y.w i).atPoint t x :=
    (ht (pt x)).connection i
  funext x
  simp only [Fields.aspect,Fields.div,Fields.curvature,Fields.square,hg,hw,hw',hz]

lemma physical (ρ : ℝ → Sph → ℝ) (F : ℝ → V3 → V3) (τ : ℝ) :
    X.physical ρ F τ =ᶠ[atTop] Y.physical ρ F τ := by
  filter_upwards [h.aspect τ] with t ht
  rw [Fields.physical,Fields.physical,ht]

lemma sky (p : Ex) : X.g.sky p =ᶠ[atTop] Y.g.sky p := by
  let s := Sobolev.scale p
  filter_upwards [h.far_fields] with t ht
  funext ij
  apply Scalar.ext
  intro x
  exact (((X.g.sky_extends p t).eq ij.1 ij.2 x).symm.trans ((ht (pt x)).metric ij.1 ij.2)).trans
    ((Y.g.sky_extends p t).eq ij.1 ij.2 x)

lemma aligned (p : Ex) (e : ℝ → GaugeAt p) : X.AlignedFamily p e ↔ Y.AlignedFamily p e := by
  let s := Sobolev.scale p
  unfold AlignedFamily
  apply exists_congr
  intro K
  refine and_congr_right' (eventually_congr ?_)
  filter_upwards [h.sky p] with r hr
  rw [Fields.size,Fields.size,hr]

end Luminosity.Fields.MatchesAbove

end NullPenrose.Uniformization.Bondi
end
