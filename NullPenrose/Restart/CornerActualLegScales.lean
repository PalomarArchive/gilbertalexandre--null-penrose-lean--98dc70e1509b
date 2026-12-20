module

public import NullPenrose.Restart.CornerActualLegRealized

/-!
# A common pair of affine intervals from the oscillation inequalities
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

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

variable {l u : Stereo.Sphere → ℝ}

theorem Factor.continuous (h : Factor l) : Continuous l := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := Stereo.core_covers x
  have hx : x ∈ Stereo.away i := (Stereo.core_inside i (interior_subset hi)).1
  have ha := (Stereo.angular_cont i).continuousAt ((Stereo.away_open i).mem_nhds hx)
  apply ((h.smooth i).continuous.continuousAt.comp ha).congr_of_eventuallyEq
  filter_upwards [(Stereo.away_open i).eventually_mem hx] with z hz
  simp only [Function.comp_apply,localFactor,Stereo.point_angular i hz]

def lower (l : Stereo.Sphere → ℝ) : ℝ := sInf (range l)

def upper (l : Stereo.Sphere → ℝ) : ℝ := sSup (range l)

def oscillation (l : Stereo.Sphere → ℝ) : ℝ := upper l / lower l

namespace Factor

variable (h : Factor l)
include h

theorem compact : IsCompact (range l) := by
  let _ : CompactSpace Stereo.Sphere :=
    isCompact_iff_compactSpace.mp NullPenrose.SphereCalculus.isCompact_S2
  exact isCompact_range h.continuous

theorem lower_le (x : Stereo.Sphere) : lower l ≤ l x :=
  csInf_le h.compact.bddBelow (mem_range_self x)

theorem le_upper (x : Stereo.Sphere) : l x ≤ upper l :=
  le_csSup h.compact.bddAbove (mem_range_self x)

theorem lower_pos : 0 < lower l := by
  have hn : (range l).Nonempty := ⟨_,mem_range_self (Stereo.point false 0)⟩
  obtain ⟨x,hx⟩ := h.compact.sInf_mem hn
  rw [lower,← hx]
  exact h.positive _

theorem upper_pos : 0 < upper l :=
  (h.positive (Stereo.point false 0)).trans_le (h.le_upper _)

theorem gap {d a : ℝ} (hgap : d * oscillation l < a) : d / lower l < a / upper l := by
  rw [div_lt_div_iff₀ h.lower_pos h.upper_pos]
  rw [oscillation,← mul_div_assoc,div_lt_iff₀ h.lower_pos] at hgap
  exact hgap

end Factor

variable {a d E H : ℝ}

/-- Until the last positive generator reaches the lower corner,
the common affine interval extends a uniform distance to the
negative side of the upper corner. -/
def common (a H : ℝ) (l u : Stereo.Sphere → ℝ) : Set ℝ :=
  Ioo ((a - H * lower l) / upper u) (a / upper u)

theorem common_open (a H : ℝ) (l u : Stereo.Sphere → ℝ) : IsOpen (common a H l u) :=
  isOpen_Ioo

theorem common_zero (hl : Factor l) (hu : Factor u) (ha : 0 < a) (hh : a / lower l < H) :
    0 ∈ common a H l u := by
  rw [div_lt_iff₀ hl.lower_pos] at hh
  exact ⟨div_neg_of_neg_of_pos (sub_neg.mpr hh) hu.upper_pos,div_pos ha hu.upper_pos⟩

theorem common_fits (hl : Factor l) (hu : Factor u) (ha : 0 < a) (hh : a / lower l < H) :
    Fits a H (common a H l u) l u := by
  have hH := (div_pos ha hl.lower_pos).trans hh
  rw [div_lt_iff₀ hl.lower_pos] at hh
  intro t ht y
  have h₁ := (div_lt_iff₀ hu.upper_pos).mp ht.1
  have h₂ := (lt_div_iff₀ hu.upper_pos).mp ht.2
  have h₃ := (mul_le_mul_of_nonneg_left (hl.lower_le y) hH.le)
  rw [mem_Ioo,lt_div_iff₀ (hl.positive y),zero_mul,div_lt_iff₀ (hl.positive y)]
  rcases le_total 0 t with h|h
  · constructor
    · exact sub_pos.mpr ((mul_le_mul_of_nonneg_left (hu.le_upper y) h).trans_lt h₂)
    · exact (sub_le_self _ (mul_nonneg h (hu.positive y).le)).trans_lt (hh.trans_le h₃)
  · constructor
    · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg h (hu.positive y).le).trans_lt ha)
    · have h₄ := mul_le_mul_of_nonpos_left (hu.le_upper y) h
      linarith

/-- The two open margins leave room for the extra width needed by the
two one-sided constructions. -/
structure Margins (a d E : ℝ) (l u : Stereo.Sphere → ℝ) (H H' V V' : ℝ) : Prop where
  old : a / lower l < H
  old_extra : H < H'
  lower_slab : H' < E / upper l
  new : d / lower u < V
  new_extra : V < V'
  upper_slab : V' < a / upper u

theorem margins (hl : Factor l) (hu : Factor u) (h₁ : a * oscillation l < E)
    (h₂ : d * oscillation u < a) : ∃ H H' V V', Margins a d E l u H H' V V' := by
  obtain ⟨H,ha,hb⟩ := exists_between (hl.gap h₁)
  obtain ⟨H',hc,he⟩ := exists_between hb
  obtain ⟨V,hf,hg⟩ := exists_between (hu.gap h₂)
  obtain ⟨V',hi,hj⟩ := exists_between hg
  exact ⟨H,H',V,V',ha,hc,he,hf,hi,hj⟩

namespace Margins

variable {H' V V' : ℝ} (h : Margins a d E l u H H' V V')
include h

theorem contains (hl : Factor l) (hu : Factor u) (ha : 0 < a) :
    Icc 0 V' ⊆ common a H l u := by
  intro t ht
  exact ⟨(common_zero hl hu ha h.old).1.trans_le ht.1,ht.2.trans_lt h.upper_slab⟩

theorem old_height (hl : Factor l) (ha : 0 < a) : 0 < H :=
  (div_pos ha hl.lower_pos).trans h.old

theorem new_height (hu : Factor u) (hd : 0 < d) : 0 < V :=
  (div_pos hd hu.lower_pos).trans h.new

theorem old_extent (hl : Factor l) {s : ℝ} (hs : s ∈ Icc 0 H') (x : Stereo.Sphere) :
    s * l x ∈ Ico 0 E :=
  ⟨mul_nonneg hs.1 (hl.positive x).le,
    (mul_le_mul hs.2 (hl.le_upper x) (hl.positive x).le (hs.1.trans hs.2)).trans_lt
      ((lt_div_iff₀ hl.upper_pos).mp h.lower_slab)⟩

theorem new_extent (hu : Factor u) {s : ℝ} (hs : s ∈ Ioc 0 d) (x : Stereo.Sphere) :
    s / u x ∈ Ioo 0 V :=
  ⟨div_pos hs.1 (hu.positive x), (div_le_div₀ (hs.1.le.trans hs.2) hs.2
    hu.lower_pos (hu.lower_le x)).trans_lt h.new⟩

theorem physical_band (hu : Factor u) {s₁ s₂ sTop s : ℝ}
    (hs₂ : s₂ < sTop) (hd : d = sTop - s₁) (hs : s ∈ Icc s₁ s₂) (x : Stereo.Sphere) :
    (sTop - s) / u x ∈ Ioo 0 V :=
  h.new_extent hu ⟨sub_pos.mpr (hs.2.trans_lt hs₂),
    by rw [hd];exact sub_le_sub_left hs.1 _⟩ x

end Margins

theorem physical_point {w : Bool → Slice → Value} (hu : Factor u)
    (s₀ sTop s : ℝ) (i : Bool) (x : Plane) :
    (reversed w (sTop - s₀) l u i).point ((sTop - s) / localFactor u i x,x) =
      toChart (0,(s - s₀) / localFactor l i x,x) := by
  simp only [reversed,leg,point,reversed_parameter,div_mul_cancel₀ _
    (hu.positive_local i x).ne',sub_sub_sub_cancel_left]


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
