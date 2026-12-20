module

public import NullPenrose.Restart.CornerEinsteinGauge
public import NullPenrose.Restart.CornerSignature
public import NullPenrose.Characteristic.QuasilinearWaveUnique

/-!
# The full source-free equations on a finite null slab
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

open Metric

namespace GaugeWave

variable {g H : Coord → Mat} {C : Coord → Coord} {Υ : Coord → ℝ}
    {ν ε V V' : ℝ} {K Ω : Set Plane}

structure Electrovacuum (g H : Coord → Mat) (ν : ℝ) (C : Coord → Coord)
    (Υ : Coord → ℝ) (p : Slice) : Prop extends ReducedField g H ν C Υ p where
  signature : Lorentzian (g (toChart p))
  temporal : Robust 1 (tensor g p)
  wave : C (toChart p) = 0
  lorenz : Υ (toChart p) = 0
  physical : EinsteinMaxwellAt g H ν (toChart p)

/-- A single transverse width works on an arbitrary compact subset of
an open angular patch. The Lorentzian signature is obtained from the
principal tensor, and the gauge equations from the two initial traces. -/
theorem compact (hε : 0 < ε) (hV : 0 < V') (hV' : V' < V)
    (hk : IsCompact K) (ho : IsOpen Ω) (hK : K ⊆ Ω)
    (h : ∀ p ∈ slab ε V Ω, ReducedField g H ν C Υ p) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ p ∈ slab d V' K, Electrovacuum g H ν C Υ p := by
  let Q := fun s x => ∀ t ∈ Icc 0 V',
    C (toChart (s,t,x)) = 0 ∧ Υ (toChart (s,t,x)) = 0 ∧
      EinsteinMaxwellAt g H ν (toChart (s,t,x))
  have hs (x) (hx : x ∈ K) :
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc 0 d, Q s y := by
    obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hK hx))
    obtain ⟨d,hd,he⟩ := propagate (x := x) hε hr hV hV' (g := g) (H := H) (ν := ν)
      (C := C) (Υ := Υ) (fun p hp => h p ⟨hp.1,hp.2.1,hr' hp.2.2⟩)
    exact ⟨d,hd.1,mem_of_superset (closedBall_mem_nhds x (half_pos hr))
      (fun y hy s hz t ht => he (s,t,y) ⟨hz,ht,hy⟩)⟩
  obtain ⟨d,hd,hd'⟩ := AngularCover.uniform_width hk hs
  have hb : ∀ p ∈ longLeg V' K, ∀ᶠ q in 𝓝 p, Robust 1 (tensor g q) := by
    intro p hp
    have hz : p.1 = 0 := hp.1
    have hh := h p ⟨by rw [hz];exact left_mem_Icc.mpr hε.le,
      ⟨hp.2.1.1,hp.2.1.2.trans hV'.le⟩,hK hp.2.2⟩
    exact (smooth_tensor (Gauge.inv_smooth hh.metric hh.nonsingular)).continuousAt
      ((robust_open 1).mem_nhds ((hh.axes (.inl hz)).1.robust one_pos))
  obtain ⟨a,ha,ha'⟩ := longLeg_tube hk hb
  filter_upwards [Ioo_mem_nhdsGT hd,Ioo_mem_nhdsGT ha,Ioo_mem_nhdsGT hε] with e h₁ h₂ h₃
  intro p hp
  obtain ⟨hc,hu,he⟩ := hd' _ hp.2.2 _ ⟨hp.1.1,hp.1.2.trans h₁.2.le⟩ _ hp.2.1
  have hr := ha' p ⟨⟨hp.1.1,hp.1.2.trans h₂.2.le⟩,hp.2⟩
  have hh := h p ⟨⟨hp.1.1,hp.1.2.trans h₃.2.le⟩,
    ⟨hp.2.1.1,hp.2.1.2.trans hV'.le⟩,hK hp.2.2⟩
  exact ⟨hh,Signature.frame he.nonsingular he.symmetric hr,hr,hc,hu,he⟩

end GaugeWave

theorem longLeg_larger {V : ℝ} {K : Set Plane} {Z : Set Slice} (hv : 0 < V)
    (hk : IsCompact K) (ho : IsOpen Z) (ha : longLeg V K ⊆ Z) :
    ∃ W > V, ∃ L : Set Plane, IsCompact L ∧ K ⊆ interior L ∧ longLeg W L ⊆ Z := by
  let φ := fun q : ℝ × Plane => ((0:ℝ),q)
  have hφ : Continuous φ := continuous_const.prodMk continuous_id
  have hh : Icc 0 V ×ˢ K ⊆ φ ⁻¹' Z := fun _ h => ha ⟨rfl,h⟩
  obtain ⟨U,Ω,hu,hΩ,h₁,h₂,he⟩ := generalized_tube_lemma isCompact_Icc hk (ho.preimage hφ) hh
  obtain ⟨δ,hδ,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (h₁ (right_mem_Icc.mpr hv.le)))
  obtain ⟨L,hL,hKL,hLΩ⟩ := exists_compact_between hk hΩ h₂
  refine ⟨V+δ,lt_add_of_pos_right _ hδ,L,hL,hKL,?_⟩
  rintro ⟨u,v,x⟩ ⟨(rfl : u = 0),hv',hx⟩
  refine he (a := (v,x)) ⟨?_,hLΩ hx⟩
  rcases le_total v V with h|h
  · exact h₁ ⟨hv'.1,h⟩
  apply hb
  rw [mem_closedBall,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  exact sub_le_iff_le_add'.mpr hv'.2

namespace Einstein

open GaugeWave (Electrovacuum ReducedField)

variable {B : GaugeData} {ν ε V W : ℝ} {Z : Set Slice} {K : Set Plane}
    {f u : Slice → Value}

def Initial (B : GaugeData) (ν : ℝ) (f : Slice → Value) (Z : Set Slice) : Prop :=
  (formula B ν).Initial f Z ∧ ∀ p ∈ Z, p ∈ axes → errors B f p = 0

def Actual (B : GaugeData) (ν : ℝ) (u : Slice → Value) :=
  Electrovacuum (metric u) (exterior (potential u)) ν
    (B.C (metric u)) (B.Υ (metric u) (potential u))

def Solved (B : GaugeData) (ν : ℝ) (f u : Slice → Value) (p : Slice) : Prop :=
  Actual B ν u p ∧ (p ∈ axes → u p = f p ∧ fderiv ℝ u p = fderiv ℝ f p)

theorem reduced (hf : ContDiff ℝ ∞ f) (h : Initial B ν f Z) (hu : ContDiff ℝ ∞ u)
    {p : Slice} (hp : p ∈ Z) (hd : (p,u p) ∈ (formula B ν).domain)
    (he : (formula B ν).op u p = 0)
    (h₁ : p ∈ axes → u p = f p ∧ fderiv ℝ u p = fderiv ℝ f p) :
    ReducedField (metric u) (exterior (potential u)) ν
      (B.C (metric u)) (B.Υ (metric u) (potential u)) p := by
  apply physical B hu hd he
  intro ha
  obtain ⟨hv,hd'⟩ := h₁ ha
  rw [hv,errors_congr B hu hf hv hd']
  exact ⟨(h.1 p hp ha).2.1,h.2 p hp ha⟩

/-- A characteristic Einstein–Maxwell existence theorem. Only the gauge
values and the restricted reduced equations on the two axes enter. The
solution is smooth up to both closed faces and retains the full first jet.
The conclusion includes the unreduced Einstein and Maxwell equations,
the two zero gauges and an actual Lorentzian coframe. -/
theorem goursat (hf : ContDiff ℝ ∞ f) (hV : 0 < V) (ho : IsOpen Z)
    (h : Initial B ν f Z) (hk : IsCompact K) (ha : longLeg V K ⊆ Z) :
    ∃ u : Slice → Value, ContDiff ℝ ∞ u ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
      ∀ p ∈ slab d V K, Solved B ν f u p := by
  obtain ⟨W,hW,L,hL,hKL,hl⟩ := longLeg_larger hV hk ho ha
  obtain ⟨a,ha',hb⟩ := longLeg_tube (Q := fun q => q ∈ Z) hL
    (fun p hp => ho.mem_nhds (hl hp))
  have hg := (formula B ν).goursat hf (hV.trans hW) ho h.1 hL hl
  obtain ⟨ε,⟨u,hu,he⟩,hε⟩ := (hg.and (Ioo_mem_nhdsGT ha')).exists
  have hr (p : Slice) (hp : p ∈ slab ε W (interior L)) :
      ReducedField (metric u) (exterior (potential u)) ν
        (B.C (metric u)) (B.Υ (metric u) (potential u)) p := by
    have hp' : p ∈ slab ε W L := ⟨hp.1,hp.2.1,interior_subset hp.2.2⟩
    have hz := hb p ⟨⟨hp.1.1,hp.1.2.trans hε.2.le⟩,hp'.2⟩
    obtain ⟨hd,he',h₁⟩ := he p hp'
    exact reduced hf h hu hz hd he' h₁
  refine ⟨u,hu,?_⟩
  filter_upwards [GaugeWave.compact hε.1 hV hW hk isOpen_interior hKL hr,
    Ioo_mem_nhdsGT hε.1] with d hd hh
  intro p hp
  have hp' : p ∈ slab ε W L := ⟨⟨hp.1.1,hp.1.2.trans hh.2.le⟩,
    ⟨hp.2.1.1,hp.2.1.2.trans hW.le⟩,interior_subset (hKL hp.2.2)⟩
  exact ⟨hd p hp,(he p hp').2.2⟩

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
