module

public import NullPenrose.Restart.CornerJetRepair
public import NullPenrose.Restart.CornerMixed
public import NullPenrose.Restart.CornerLegInitial
public import NullPenrose.Restart.CornerStereoTargets

/-!
# Joining the two optical targets through their solved normal jets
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

namespace Einstein

open scoped Matrix.Norms.Operator

open Hierarchy (Target Through initialCorrection)
open Mixed (center)
open Leg (Parameters)

variable {s : Face} {f g h : Slice → Value} {B : GaugeData} {ν : ℝ} {p : Slice}
    {Z : Set Slice} {x : Plane} {F₀ : Face → Slice → Value}

theorem Fixed.transfer (hf : Fixed s f g p) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hv : h p = g p) (hd : first h p = first g p) : Fixed s f h p := by
  have hm : pdM (Einstein.metric h) (toChart p) = pdM (Einstein.metric g) (toChart p) := by
    rw [metric_first hh,metric_first hg,hd]
  have ha : pdA (Einstein.potential h) (toChart p) = pdA (Einstein.potential g) (toChart p) := by
    rw [potential_first hh,potential_first hg,hd]
  constructor
  · rw [← hf.metric,Einstein.metric,Einstein.metric,from_to,hv]
  · rw [← hf.potential,Einstein.potential,Einstein.potential,from_to,hv]
  · rw [hm]; exact hf.tangent
  · rw [ha]; exact hf.form
  · rw [hm]; exact hf.shift
  rw [ha]; exact hf.electric

theorem at_center (s : Face) (x : Plane) : s.includeLeg (0,x) = center x := by
  cases s <;> rfl

theorem at_face (s : Face) (z : Parameters) : toChart (s.includeLeg z) s.n = 0 := by
  cases s <;> rfl

/-- Data supplied separately on the two characteristic strips. The free
high-weight transverse entries can differ arbitrarily at their intersection. -/
structure Targets (B : GaugeData) (ν : ℝ) (f : Face → Slice → Value) (Z : Set Slice) :
    Prop where
  smooth : ∀ s, ContDiff ℝ ∞ (f s)
  leg : ∀ s : Face, Target s.n s.t B ν (f s) (Stereo.axisSection s.n Z)
  canonical : ∀ (s : Face) z, s.includeLeg z ∈ Z →
    Canonical (symbol (s.includeLeg z,f s (s.includeLeg z)))
  meet : ∀ x, center x ∈ Z → f .u (center x) = f .v (center x)
  low : ∀ (s : Face) x, center x ∈ Z →
    Through s.n s.t 0 (initialCorrection s.n (f s) (f s.opposite) x) 0

structure SolvedJet (B : GaugeData) (ν : ℝ) (s : Face) (f g : Slice → Value)
    (p : Slice) : Prop where
  value : g p = f p
  fixed : Fixed s f g p
  equation : (formula B ν).op g p = 0

theorem SolvedJet.transfer (h₀ : SolvedJet B ν s f g p) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (he : Mixed.Preserved (formula B ν) h g p) :
    SolvedJet B ν s f h p :=
  ⟨he.value.trans h₀.value,h₀.fixed.transfer hg hh he.value he.derivative,
    he.equation.trans h₀.equation⟩

structure SolvedOne (B : GaugeData) (ν : ℝ) (f : Face → Slice → Value) (s : Face)
    (g : Slice → Value) (K : Set Parameters) : Prop where
  smooth : ContDiff ℝ ∞ g
  axis : ∀ z ∈ K, SolvedJet B ν s (f s) g (s.includeLeg z)
  normal : ∀ x, (0,x) ∈ K → first g (center x) s.n = first (f s.opposite) (center x) s.n
  tangent : ∀ x, first g (center x) s.t = first (f s) (center x) s.t

theorem Targets.solve_one (h : Targets B ν F₀ Z) (s : Face) {K : Set Parameters}
    (hc : IsCompact K) (hi : MapsTo s.includeLeg K Z) :
    ∃ g, SolvedOne B ν F₀ s g K := by
  have hi' : ∀ z ∈ K, toChart (s.includeLeg z) ∈ Stereo.axisSection s.n Z := by
    intro z hz
    exact ⟨at_face _ _,by rw [from_to]; exact hi hz⟩
  obtain ⟨Y,hY⟩ := (h.leg s).solve_with_corner (h.smooth s) hc hi'
    (Hierarchy.initialCorrection_smooth _ (h.smooth s) (h.smooth s.opposite))
    (fun x hx => h.low s x (by rw [← at_center s]; exact hi hx))
  have h₀ := single_repaired s (h.smooth s) hY.smooth
  have hg := (h.smooth s).add (s.attach_smooth hY.smooth)
  refine ⟨_,hg,?_,?_,?_⟩
  · intro z hz
    exact ⟨(h₀ z.2).value,(h₀ z.2).fixed (h.smooth s) hg (hY.low _ hz),
      (h₀ z.2).op (h.smooth s) hg hY.smooth (hY.equation _ hz) (h.canonical _ _ (hi hz))⟩
  · intro x hx
    have he := (h₀ x).derivative 0
    rw [at_center] at he
    exact he.trans (hY.corrected_corner hx)
  intro x
  rw [← at_center s]
  exact s.first_restrict hg (h.smooth s) (h₀ x).trace (0,x) s.distinct.symm

variable {G : Face → Slice → Value} {K : Face → Set Parameters}

theorem Targets.compatible (h : Targets B ν F₀ Z)
    (hg : ∀ s, SolvedOne B ν F₀ s (G s) (K s))
    (hz : center x ∈ Z) (hk : ∀ s, (0,x) ∈ K s) :
    Mixed.Compatible (formula B ν) (G .u) (G .v) x := by
  have ha (s : Face) := (hg s).axis _ (hk s)
  simp only [at_center] at ha
  refine ⟨(ha .u).value.trans ((h.meet _ hz).trans (ha .v).value.symm),
    ((hg .u).tangent x).trans ((hg .v).normal x (hk .v)).symm,
    ((hg .u).normal x (hk .u)).trans ((hg .v).tangent x).symm,?_,
    (ha .u).equation,(ha .v).equation⟩
  rw [(ha .v).value,← at_center .v]
  exact h.canonical .v _ (by rw [at_center]; exact hz)

/-- Join the solved transverse jets without prescribing a common
extension of the input fields off their respective strips. -/
theorem Targets.solve_both (h : Targets B ν F₀ Z) (hc : ∀ s, IsCompact (K s))
    (hi : ∀ s : Face, MapsTo s.includeLeg (K s) Z) {W : Set Slice}
    (hw : IsOpen W) (hwz : W ⊆ Z)
    (hk : ∀ (s : Face) z, s.includeLeg z ∈ W → z ∈ K s)
    (ho : ∀ (s : Face) z, s.includeLeg z ∈ W → center z.2 ∈ W) :
    ∃ g, ContDiff ℝ ∞ g ∧ ∀ (s : Face) z, s.includeLeg z ∈ W →
      SolvedJet B ν s (F₀ s) g (s.includeLeg z) := by
  choose G hg using fun s => h.solve_one s (hc s) (hi s)
  have hd := Crossing.correct_smooth (hg .u).smooth (hg .v).smooth
  refine ⟨_,hd,?_⟩
  rintro s ⟨t,x⟩ hz
  have hm : ∀ᶠ y in 𝓝 x, Mixed.Compatible (formula B ν) (G .u) (G .v) y := by
    filter_upwards [center.continuous.continuousAt.tendsto.eventually
      (hw.eventually_mem (ho s _ hz))] with y hy
    exact h.compatible hg (hwz hy) (fun r => hk r _ (by rw [at_center]; exact hy))
  have ha := (hg s).axis _ (hk _ _ hz)
  refine ha.transfer (hg s).smooth hd ?_
  have hcan := h.canonical s _ (hwz hz)
  rw [← ha.value] at hcan
  cases s
  · exact Mixed.correct_preserved (hg .u).smooth (hg .v).smooth hm .u t hcan
  exact Mixed.correct_preserved (hg .u).smooth (hg .v).smooth hm .v t hcan

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
