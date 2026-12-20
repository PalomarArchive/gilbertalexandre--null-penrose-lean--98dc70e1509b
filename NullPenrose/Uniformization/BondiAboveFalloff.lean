module

public import NullPenrose.Uniformization.BondiAboveOrders
public import NullPenrose.Uniformization.BondiConormalIntercept
public import NullPenrose.Uniformization.BondiCompactCut

/-!
# Preservation of the smooth data under continuation

The far fields give precisely the original differentiated orders.
On the lower graph the pressure also uses the first derivatives
of the moving screen, so its agreement follows from the local
metric identity.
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

open Transport

variable {X Y : Fields} {C : Cut} (h : X.MatchesAbove Y C)

lemma perturb_smooth (X : Fields) (i j : Idx) (k : ℕ) :
    ContDiff ℝ k (SkyFamily.perturb X i j) :=
  ((X.g i j).smooth.of_le (by simp)).sub
    ((show ContDiff ℝ k (sphere i j) by unfold sphere;fun_prop).comp contDiff_snd)

def falloff (P : Falloff X) : Falloff Y where
  front := P.front
  metric := by
    intro i j
    obtain ⟨b,hb⟩ := h.far
    exact (P.metric i j).far (perturb_smooth Y i j 5) (b := b)
      fun z hz => congrArg (· - _) ((hb z hz.le).metric i j)
  outgoing := by
    obtain ⟨b,hb⟩ := h.far
    exact P.outgoing.far (Y.j.smooth.of_le (by simp)) (b := b) fun z hz => (hb z hz.le).outgoing
  incoming := by
    obtain ⟨b,hb⟩ := h.far
    exact P.incoming.far (b := b) fun z hz => (hb z hz.le).incoming
  connection := by
    intro i
    obtain ⟨b,hb⟩ := h.far
    exact (P.connection i).far ((Y.w i).smooth.of_le (by simp)) (b := b)
      fun z hz => (hb z hz.le).connection i
  pressure := by
    obtain ⟨b,hb⟩ := h.far
    exact P.pressure.far (Y.z.smooth.of_le (by simp)) (b := b)
      fun z hz => congrArg (fun t => z.1 ^ 2 * t + z.1) (hb z hz.le).pressure

include h

lemma conormal (hk : Conormal X) : Conormal Y := by
  obtain ⟨b,hb⟩ := h.far
  exact ⟨fun i j k => (hk.metric i j k).far (perturb_smooth Y i j k) (b := b)
      (fun z hz => congrArg (· - _) ((hb z hz.le).metric i j)),
    fun k => (hk.outgoing k).far (Y.j.smooth.of_le (by simp)) (b := b)
      fun z hz => (hb z hz.le).outgoing⟩

lemma graphVector (x : Sph) :
    Compact.graphVector X C =ᶠ[𝓝 (pt x)] Compact.graphVector Y C := by
  let z : V3 → Base3 := fun v => (C.radius v,v)
  have hc : Continuous z := C.smooth.continuous.prodMk continuous_id
  have he : ∀ᶠ y in 𝓝 (pt x), ∀ i j, (X.g i j).val (z y) = (Y.g i j).val (z y) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hc.tendsto _).eventually (h.inner _ x le_rfl i j)
  filter_upwards [he] with y hy
  unfold z at hy
  simp only [Compact.graphVector,hy]

lemma kappa (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) :
    X.kappa r (pt x) = Y.kappa r (pt x) := by
  have he (i j : Idx) : X.g.atRadius r i j (pt x) = Y.g.atRadius r i j (pt x) :=
    (h.agree r x hr).metric i j
  have hd (i j : Idx) : X.g.dot.atRadius r i j (pt x) = Y.g.dot.atRadius r i j (pt x) :=
    congrArg (fun d : Base3 →L[ℝ] ℝ => d (1,0)) (h.inner r x hr i j).fderiv_eq
  have hj : X.j.atRadius r (pt x) = Y.j.atRadius r (pt x) := (h.agree r x hr).outgoing
  simp only [Fields.kappa,traceSq,Ambient.raise,Ambient.inverse,adj,Pi.sub_apply,he,hd,hj]

lemma graphPressure (x : Sph) :
    Compact.graphPressure X C (pt x) = Compact.graphPressure Y C (pt x) := by
  have hv := h.graphVector x
  have he := h.agree _ x le_rfl
  simp only [Compact.graphPressure,hv.eq_of_nhds,hv.fderiv_eq,h.kappa _ x le_rfl,
    he.connection,he.pressure]

end Luminosity.Fields.MatchesAbove

end NullPenrose.Uniformization.Bondi
end
