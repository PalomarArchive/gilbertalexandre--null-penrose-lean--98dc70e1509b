module

public import NullPenrose.Uniformization.BondiSpacetimeCanonical

/-!
# Converse identification by the luminosity equations

If the smooth coefficient profiles obey the Bondi coordinate identities
and the two transport equations, their source terms coincide with the
Ricci contractions of the given spacetime. Localize the comparison at
a slightly lower radius to avoid an extension assumption there.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff

namespace Sachs
namespace Metric
namespace Canonical


variable {M : Metric} {X : Fields} {a r : ℝ}
  (h : M.Regular a) (hg : X.g = M.slice) (hc : M.profiles.Coordinates X a)
  (hr : a < r)


include h hg hc

theorem induced : M.Induces X a where
  regular := h
  metric := by rw [hg]; intros; rfl
  connection := by
    intro r hr x i
    have hw := hc.shift r hr x i
    rw [hg,h.shift hr] at hw
    have hq : 0 < M.profiles.Q.atPoint r x := (h.cut hr x).lapse
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hq.ne') (sub_left_inj.mp hw.symm)
  acceleration := by
    intro r hr x
    have hq : 0 < M.profiles.Q.atPoint r x := (h.cut hr x).lapse
    exact mul_right_cancel₀ hq.ne' ((hc.lapse r hr x).symm.trans (h.lapse hr x))
  pressure := by
    intro r hr x
    have hq : 0 < M.profiles.Q.atPoint r x := (h.cut hr x).lapse
    exact mul_left_cancel₀ hq.ne' ((hc.expansion r hr x).trans (h.expansion hr x).symm)

include hr in
lemma ricci (x : Sph) : 2 * X.j.atPoint r x = M.ricciLL r x := by
  have hk := (induced h hg hc).acceleration r hr x
  rw [Fields.kappa,hg,h.nonaffinity_eq hr] at hk
  have ht := h.start.trans hr
  exact add_left_cancel (mul_left_cancel₀ (div_ne_zero ht.ne' two_ne_zero) hk)

def corrected (X : Fields) (Y : Fields) : Fields := {X with J := Y.J, e := Y.e}

theorem corrected_restriction {b : ℝ} (hab : a < b) :
    M.Restriction (corrected X (traces h hab)) b := by
  have hi := induced h hg hc
  have ht := restriction h hab
  exact ⟨ht.regular,hg,fun r hr => hi.connection r (hab.trans hr),
    fun r hr => hi.pressure r (hab.trans hr),fun r hr => ricci (X := X) h hg hc (hab.trans hr),
    ht.mixed,ht.incoming⟩

variable {p : Ex} (s : X.Solves p a)

include s in
theorem of_coordinates : M.Restriction X a := by
  have hi := induced h hg hc
  refine ⟨h,hg,hi.connection,hi.pressure,fun _ hr => ricci h hg hc hr,?_,?_⟩
  · intro r hr x i
    obtain ⟨b,hb,hbr⟩ := exists_between hr
    have ht := corrected_restriction h hg hc hb
    rw [←ht.mixed _ hbr]
    have hw := (s.connection _ hr x i).symm.trans (ht.connection_equation hbr x i)
    have ht' := h.start.trans hr
    exact add_left_cancel (mul_left_cancel₀ (pow_ne_zero 2 ht'.ne') hw)
  intro r hr x
  obtain ⟨b,hb,hbr⟩ := exists_between hr
  have ht := corrected_restriction h hg hc hb
  rw [←ht.incoming _ hbr]
  have hw := (s.luminosity _ hr x).symm.trans (ht.luminosity_equation hbr x)
  have ht' := h.start.trans hr
  exact mul_left_cancel₀ (pow_ne_zero 2 ht'.ne') (add_left_cancel hw)

end Canonical
end Metric
end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
