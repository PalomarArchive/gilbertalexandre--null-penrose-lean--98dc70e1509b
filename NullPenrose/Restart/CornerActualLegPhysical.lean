module

public import NullPenrose.Restart.CornerActualLegParameter

/-!
# An open collar in the original physical coordinates
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open Chart.Einstein

variable {E : OpenPartialHomeomorph Site Site} {s₀ s₁ s₂ sTop : ℝ}
    {l u : Stereo.Sphere → ℝ} {χ : Bool → Spacetime → Spacetime} {D : Set Plane}
    {A H H' V V' δ b d : ℝ} {O : Set ℝ}

theorem meets_strip (hl : Factor l) (hu : Factor u)
    (he : Diffeomorphism χ (sTop - s₀) l u D (Icc 0 V) δ O E)
    (hm : Margins (sTop - s₀) (sTop - s₁) A l u H H' V V')
    (hs₂ : s₂ < sTop) {s : ℝ} (hs : s ∈ Icc s₁ s₂) (x : Stereo.Sphere) :
    (0,s,x) ∈ (physical E s₀ hl).target ∧
    (physical E s₀ hl).symm (0,s,x) = (0,(sTop - s) / u x,x) ∧
    (sTop - s) / u x ∈ Ioo 0 V := by
  have ht := hm.physical_band hu hs₂ rfl hs x
  have htk := Ioo_subset_Icc_self ht
  have hp : (0,(sTop - s) / u x,x) ∈ (physical E s₀ hl).source :=
    ⟨he.domain ⟨rfl,htk,mem_univ _⟩,mem_univ _⟩
  have hq : physical E s₀ hl (0,(sTop - s) / u x,x) = (0,s,x) := by
    rw [physical_at hl he htk,div_mul_cancel₀ _ (hu.positive x).ne']
    congr 2
    ring
  exact ⟨hq ▸ (physical E s₀ hl).map_source hp,
    by rw [← hq,(physical E s₀ hl).left_inv hp],ht⟩

def strip (b d V : ℝ) : Set Site := Ioo b d ×ˢ Ioo 0 V ×ˢ univ

theorem strip_open (b d V : ℝ) : IsOpen (strip b d V) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)

theorem recover (hl : Factor l) (hu : Factor u)
    (he : Diffeomorphism χ (sTop - s₀) l u D (Icc 0 V) δ O E)
    (hm : Margins (sTop - s₀) (sTop - s₁) A l u H H' V V')
    (hs₂ : s₂ < sTop) (hb : b < 0) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set ℝ, IsOpen W ∧ Icc s₁ s₂ ⊆ W ∧
      band ε W ⊆ (physical E s₀ hl).target ∩
        (physical E s₀ hl).symm ⁻¹' strip b d V := by
  apply uniform_box isCompact_Icc
    ((physical E s₀ hl).symm.isOpen_inter_preimage (strip_open b d V))
  rintro ⟨t,s,x⟩ ⟨ht,hs,_⟩
  have ht₀ : t = 0 := ht
  subst t
  obtain ⟨hy,heq,hs'⟩ := meets_strip hl hu he hm hs₂ hs x
  exact ⟨hy,by rw [mem_preimage,heq]; exact ⟨⟨hb,hd⟩,hs',mem_univ _⟩⟩

/-- A chart from the physical affine cylinder to the two-sided solution
in the coordinates of the upper corner. The domain contains a rectangular
open neighbourhood of the whole prescribed band. -/
structure PhysicalCollar (Y : OpenPartialHomeomorph Site Site)
    (s₁ s₂ sTop : ℝ) (u : Stereo.Sphere → ℝ) (b d V ε : ℝ) (W : Set ℝ) : Prop where
  positive : 0 < ε
  opened : IsOpen W
  contains : Icc s₁ s₂ ⊆ W
  domain : band ε W ⊆ Y.source
  lands : MapsTo Y (band ε W) (strip b d V)
  smooth : Smooth Y
  smooth_inv : Smooth Y.symm
  affine : ∀ s ∈ Icc s₁ s₂, ∀ x, Y (0,s,x) = (0,(sTop - s) / u x,x)

theorem physical_collar {ν a : ℝ} {J : Set ℝ}
    {G : Stereo.MetricFamily} {T : Stereo.PotentialFamily} {w : Bool → Slice → Value}
    (h : Normalized w (reversed w (sTop - s₀) l u) ν a O J D G T χ)
    (hl : Factor l) (hu : Factor u)
    (hm : Margins (sTop - s₀) (sTop - s₁) A l u H H' V V')
    (ho : Icc 0 V ⊆ O) (hs₂ : s₂ < sTop) (hb : b < 0) (hd : 0 < d) :
    ∃ δ O' E, Diffeomorphism χ (sTop - s₀) l u D (Icc 0 V) δ O' E ∧
      ∃ ε W, PhysicalCollar (physical E s₀ hl).symm s₁ s₂ sTop u b d V ε W := by
  obtain ⟨δ,O',E,he⟩ := diffeomorphism h hl hu isCompact_Icc ho
  obtain ⟨ε,hε,W,hW,hc,hb⟩ := recover hl hu he hm hs₂ hb hd
  obtain ⟨hf,hg⟩ := physical_smooth (s₀ := s₀) hl he
  exact ⟨δ,O',E,he,ε,W,hε,hW,hc,fun _ hz => (hb hz).1,fun _ hz => (hb hz).2,
    hg,hf,fun _ hs x => (meets_strip hl hu he hm hs₂ hs x).2.1⟩


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
