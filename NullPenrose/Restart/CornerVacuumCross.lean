module

public import NullPenrose.Restart.CornerVacuumData
public import NullPenrose.Restart.CornerGeometric

/-!
# Gauge-compatible charge conjugation at the second corner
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

namespace Vacuum

/-- Keep the same gravitational source, with no prescribed scalar. -/
def short_homogeneous (B : LegSources 0) : LegSources 0 where
  h := B.h
  ψ := 0
  smooth_h := B.smooth_h
  smooth_ψ _ := contDiff_const
  covariant := B.covariant
  invariant _ _ _ _ _ := rfl

theorem revise_homogeneous (S : Sources) (B : LegSources 0) :
    (S.revise_short B).homogeneous = S.homogeneous.revise_short (short_homogeneous B) := by
  have hz : revise (E := ℝ) 0 0 = 0 := by
    funext i p
    simp [revise]
  simp only [Sources.homogeneous,Sources.revise_short,short_homogeneous,hz]

variable {L : LegPatch 1 0 O D G 0} {R : LegPatch 0 1 P D H 0}

theorem incoming (h : Incoming L R ν a V S) : Incoming L R ν a V S.homogeneous := by
  refine ⟨h.negative,h.positive,h.long,h.short,h.fields,h.geometric,h.overlap,?_⟩
  intro i p hp hq hx
  apply Prod.ext
  · have hh := congrArg Prod.fst (h.assigned i p hp hq hx)
    exact hh
  simp [Sources.homogeneous,assigned,bare,GaugeData.Υ,GaugeData.lorenzGauge,
    GaugeData.Da,pd_zero]

theorem agreement {B : LegSources 0} {E : Set Plane} (h : S.ShortAgreement B i a E) :
    S.homogeneous.ShortAgreement (short_homogeneous B) i a E :=
  fun t ht x hx => ⟨(h t ht x hx).1,rfl⟩

variable (h : Incoming L R ν a V S)
include h

variable (hL : Traces 1 0 O G 0) (hR : Traces 0 1 P H 0) (hm : Compatible D G H 0 0)
    (eL : DataEquations 1 0 ν O D G 0) (eR : DataEquations 0 1 ν P D H 0)
    (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (hU : 0 < U) (hP : Icc 0 U ⊆ P)
include hL hR hm eL eR pL pR hU hP

theorem on_incoming :
    ∃ (B : LegSources 0), ∃ f W,
      (∀ i, S.ShortAgreement B i a (cover.angle i).target) ∧
      Prepared L R ν U V (S.revise_short B).homogeneous f W := by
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

  obtain ⟨f,W,hw⟩ := prepare hL hR h.positive.le h.long hU.le hP ho hc ht
  exact ⟨B,f,W,hb,hw⟩

theorem cross (hv : 0 < V') (hv' : V' < V) :
    ∃ b ∈ Ioo a 0, ∃ d ∈ Ioo 0 U, ∃ S' : Sources, ∃ w,
      TwoSided cover S'.data ν L.fields w action b d V' ∧
      ∀ i, ∀ q ∈ slab d V' (cover.common i i), (w i q).2 = 0 := by
  obtain ⟨B,f,W,hb,hr⟩ := on_incoming h hL hR hm eL eR pL pR hU hP
  obtain ⟨d,hd,w,hw,hz⟩ := solve hr rfl hU hv hv'
  rw [revise_homogeneous] at hr hw
  have hm' := incoming h
  have hn : ∀ᶠ b in 𝓝[<] (0:ℝ), b ∈ Ioo a 0 := Ioo_mem_nhdsLT h.negative
  obtain ⟨b,⟨⟨h₀,hk⟩,ha⟩⟩ :=
    ((hn.and (hm'.known hU.le hr)).and (hm'.actual_strip pL pR)).exists
  refine ⟨b,h₀,d,hd,S.homogeneous.revise_short (short_homogeneous B),w,?_,hz⟩
  apply Sources.paste h₀.1 h₀.2 hd.1 hv hv'.le
    (fun i => (hr.solved i).smooth) (fun i => agreement (hb i)) hk _ ha hw.physical
  exact fun i j => (h.overlap i j).mono
    (prod_mono (Icc_subset_Icc_left h₀.1.le) Subset.rfl)

end Vacuum

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
