module

public import NullPenrose.Restart.CornerIncoming

/-!
# Smooth revision of the reduced gauges across the upper corner
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

open Crossing (strip collar KnownSide ConsistentStrip TwoSided)
open scoped Matrix.Norms.Operator

variable {a b d : ℝ} {S : Sources}
    {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {W : Bool → Set Slice} {f g : Bool → Slice → Value} {p : Spacetime}

namespace Incoming

variable (h : Incoming L R ν a V S)
include h

variable {B : LegSources 0} {J : Set ℝ} {E : Set Plane}
    (he : ∀ i, ∀ z ∈ LegStrip 0 1 J E,
      (B.h i z,B.ψ i z) = Stereo.assigned (H i) (T i) z)
    (hJ : Icc a 0 ⊆ J) (hE : E ⊆ D)
include he hJ hE

theorem agreed (i : Bool) (hp : p ∈ LegStrip 0 1 (Icc a 0) E) :
    S.h i p = B.h i p ∧ S.ψ i p = B.ψ i p := by
  have hp' := strip_mono 0 1 Subset.rfl hE hp
  have hx := h.long (left_mem_Icc.mpr h.positive.le)
  have hh := h.assigned i p hp.2.1 (by rw [hp.1];exact hx) hp'.2.2
  have hh' := he i p (strip_mono 0 1 hJ Subset.rfl hp)
  rw [h.fields.gauges i hp'] at hh'
  exact Prod.mk.inj (hh.trans hh'.symm)

theorem revised (i : Bool) (hq : q ∈ J ×ˢ O ×ˢ E) (hu : q.1 = 0) :
    GaugeData.Leg.Prescription 1 0 ((S.revise_short B).data i) (G i) (A i) (toChart q) := by
  have hd : (fromChart (toChart q)).2.2 ∈ E := by rw [from_to];exact hq.2.2
  have hx : toChart q 1 ∈ Icc a 0 := by
    change q.1 ∈ Icc a 0
    rw [hu]; exact right_mem_Icc.mpr h.negative.le
  apply L.prescribe ⟨hu,hq.2.1,hE hd⟩
  have hy : Stereo.short (toChart q) ∈ LegStrip 0 1 (Icc a 0) E := by
    refine ⟨rfl,hx,?_⟩
    have hh : (fromChart (Stereo.short (toChart q))).2.2 = (fromChart (toChart q)).2.2 := by
      ext a;fin_cases a <;> rfl
    rwa [hh]
  have hh := S.revised_known B (p := toChart q) (h.agreed he hJ hE i hy)
  exact (Prod.ext hh.1 hh.2).trans (h.assigned i _ hx hq.2.1 (hE hd))

theorem agreement (ht : ∀ i, (cover.angle i).target ⊆ E) (i : Bool) :
    S.ShortAgreement B i a (cover.angle i).target := by
  intro t ht' x hx
  exact h.agreed he hJ hE i ⟨rfl,Ioo_subset_Icc_self ht',by rw [from_to];exact ht i hx⟩

omit he hJ hE

theorem extension (hR : Traces 0 1 P H T) (hU : 0 ≤ U) (hP : Icc 0 U ⊆ P) :
    ∃ (B : LegSources 0) (Z : Set Slice), IsOpen Z ∧ Z ⊆ P ×ˢ O ×ˢ D ∧
      (∀ i, slab U V (closure (cover.angle i).target) ⊆ Z) ∧
      (∀ i, S.ShortAgreement B i a (cover.angle i).target) ∧
      (∀ i, ∀ q ∈ Z, q.1 = 0 → GaugeData.Leg.Prescription 1 0
        ((S.revise_short B).data i) (G i) (A i) (toChart q)) ∧
      (∀ i, ∀ q ∈ Z, q.2.1 = 0 → GaugeData.Leg.Prescription 0 1
        ((S.revise_short B).data i) (H i) (T i) (toChart q)) := by
  have hi : Icc a U ⊆ P := by
    intro t ht
    rcases le_total t 0 with hl|hr
    · exact h.short ⟨ht.1,hl⟩
    exact hP ⟨hr,ht.2⟩
  obtain ⟨M,hM,h₁,h₂⟩ := normal_exists_closure_subset isClosed_Icc R.opened hi
  obtain ⟨N,hN,h₃,h₄⟩ := normal_exists_closure_subset isClosed_closure L.window (L.covers true)
  have hn (i : Bool) : closure (cover.angle i).target ⊆ N := h₃
  have hc (i : Bool) : (cover.angle i).target ⊆ closure N :=
    subset_closure.trans ((hn i).trans subset_closure)
  obtain ⟨B,hb⟩ := R.extension hR isClosed_closure h₂ isClosed_closure h₄ hc

  have hj : Icc a 0 ⊆ closure M := (Icc_subset_Icc_right hU).trans (h₁.trans subset_closure)
  refine ⟨B,M ×ˢ O ×ˢ N,hM.prod (L.opened.prod hN),
    prod_mono (subset_closure.trans h₂) (prod_mono Subset.rfl (subset_closure.trans h₄)),
    fun i => prod_mono ((Icc_subset_Icc_left h.negative.le).trans h₁)
      (prod_mono h.long (hn i)),h.agreement hb hj h₄ hc,?_,?_⟩
  · intro i q hq hu
    exact h.revised hb hj h₄ i ⟨subset_closure hq.1,hq.2.1,subset_closure hq.2.2⟩ hu
  intro i q hq hv
  have hp : toChart q ∈ LegStrip 0 1 (closure M) (closure N) :=
    ⟨hv,subset_closure hq.1,by rw [from_to];exact subset_closure hq.2.2⟩
  apply R.prescribe (strip_mono 0 1 h₂ h₄ hp)
  have ht := S.revised_trace B (i := i) (p := toChart q) hv
  exact (Prod.ext ht.1 ht.2).trans (hb i _ hp)

variable (hL : Traces 1 0 O G A) (hR : Traces 0 1 P H T) (hm : Compatible D G H A T)
    (eL : DataEquations 1 0 ν O D G A) (eR : DataEquations 0 1 ν P D H T)
    (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (hU : 0 < U) (hP : Icc 0 U ⊆ P)
include hL hR hm eL eR pL pR hU hP

theorem prepare :
    ∃ (B : LegSources 0), ∃ f W,
      (∀ i, S.ShortAgreement B i a (cover.angle i).target) ∧
      Prepared L R ν U V (S.revise_short B) f W := by
  obtain ⟨B,Z,ho,hz,hc,hb,hl,hr⟩ := h.extension hR hU.le hP
  have h₁ (i) : Hierarchy.Target 1 0 ((S.revise_short B).data i) ν
      (L.fields i) (axisSection 1 Z) :=
    L.target eL ho (fun _ hp => ⟨hp.1,(hz hp.2).2.1,(hz hp.2).2.2⟩) (hl i)
  have h₂ (i) : Hierarchy.Target 0 1 ((S.revise_short B).data i) ν
      (R.fields i) (axisSection 0 Z) :=
    R.target eR ho (fun _ hp => ⟨hp.1,(hz hp.2).1,(hz hp.2).2.2⟩) (hr i)
  have ht (i) := targets_of_legs L R pL pR hm
    (h.long (left_mem_Icc.mpr h.positive.le)) (hP (left_mem_Icc.mpr hU.le))
    hz (h₁ i) (h₂ i)

  choose W f hw hf he using fun i =>
    (ht i).prepare hU.le h.positive.le (target_compact i) ho (hc i)
  refine ⟨B,f,W,hb,fun i => (hw i).opened,fun i => (hw i).cover,hf,he,?_⟩
  apply axis_transfer L R hL hR h.long hP
  intro i q hq
  have hi := (hw i).cover (shrink_slab le_rfl le_rfl subset_closure hq)
  exact ⟨fun hu => ((hf i).axis .u q hi hu).value,
    fun hv => ((hf i).axis .v q hi hv).value⟩

/-- Smooth crossing through the reversed long leg, retaining the full
one-sided jets. The input geometry is the known physical solution and
a transverse extension solving only its characteristic constraints. -/
theorem cross (hv : 0 < V') (hv' : V' < V) :
    ∃ b ∈ Ioo a 0, ∃ d ∈ Ioo 0 U, ∃ (B : LegSources 0), ∃ f w,
      Realized L R ν d V' (S.revise_short B) f w ∧
      TwoSided cover (S.revise_short B).data ν L.fields w action b d V' := by
  obtain ⟨B,f,W,hb,hr⟩ := h.prepare hL hR hm eL eR pL pR hU hP
  obtain ⟨d,hd,w,hw⟩ := hr.solve hU hv hv'
  have hn : ∀ᶠ b in 𝓝[<] (0:ℝ), b ∈ Ioo a 0 := Ioo_mem_nhdsLT h.negative
  obtain ⟨b,⟨⟨h₀,hk⟩,ha⟩⟩ :=
    ((hn.and (h.known hU.le hr)).and (h.actual_strip pL pR)).exists
  refine ⟨b,h₀,d,hd,B,f,w,hw,?_⟩
  apply Sources.paste h₀.1 h₀.2 hd.1 hv hv'.le
    (fun i => (hr.solved i).smooth) hb hk _ ha hw.physical
  exact fun i j => (h.overlap i j).mono
    (prod_mono (Icc_subset_Icc_left h₀.1.le) Subset.rfl)

end Incoming

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
