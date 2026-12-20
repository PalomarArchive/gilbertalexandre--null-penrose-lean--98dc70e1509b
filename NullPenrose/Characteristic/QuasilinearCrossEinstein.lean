module

public import NullPenrose.Characteristic.QuasilinearCrossEinsteinData
public import NullPenrose.Restart.CornerActualCongr

/-!
# The physical Einstein–Maxwell equations across the joining hypersurface
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.Einstein
open NullPenrose.Characteristic.Quasilinear.Wave
open NullPenrose.ShearedFit.RN.Pulse.Development
open scoped Matrix.Norms.Operator

variable {X ι : Type} [TopologicalSpace X]
  {C : AngularCover X ι} {B : ι → GaugeData} {ν a b U V W : ℝ}
  {f r g : ι → Slice → Value} {A : ι → ι → Slice → Value →L[ℝ] Value}
  {Z : ι → Set Slice}

/-- The local fields solve the geometric equations in a two-sided open
time interval. Their overlap identities hold on closed angular cores whose
interiors cover the sphere. -/
structure TwoSided (C : AngularCover X ι) (B : ι → GaugeData) (ν : ℝ)
    (f g : ι → Slice → Value) (A : ι → ι → Slice → Value →L[ℝ] Value)
    (a b V : ℝ) : Prop where
  joined : Joined C (fun i => formula (B i) ν) f g A a b V
  physical : ∀ i, ∀ q ∈ collar a b V (C.common i i),
    Actual (B i) ν (patch f g i) q

theorem paste_actual (ha : a < 0) (hb : 0 < b) (hw : 0 < W) (hv : W ≤ V)
    (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (hf : ∀ i, KnownSide (formula (B i) ν) (f i) (r i) a V (C.angle i).target)
    (he : ConsistentStrip C f A a 0 V)
    (hp : ∀ i, ∀ q ∈ strip a 0 V (C.common i i), Actual (B i) ν (f i) q)
    (hg : Development C B ν r g A b W) : TwoSided C B ν f g A a b W := by
  have h := paste ha hb hw hv hr hf he hg.reduced hg.overlap
  refine ⟨h,?_⟩
  intro i q hq
  have hq' : q ∈ collar a b W (C.angle i).target :=
    ⟨hq.1,hq.2.1,(C.common_subset i i hq.2.2).1⟩
  have hs : ContDiffAt ℝ ∞ (patch f g i) q := (h.chart i).solves.smooth q hq'
  rcases le_total q.1 0 with hl | hu
  · have ht : q.2.1 ∈ Icc 0 V := Icc_subset_Icc_right hv (Ioo_subset_Icc_self hq.2.1)
    have hm : q.1 ∈ Icc a 0 := ⟨hq.1.1.le,hl⟩
    exact (hp i q ⟨hm,ht,hq.2.2⟩).congr hs
      ((hf i).smooth_at ⟨hm,ht,hq'.2.2⟩) ((h.chart i).left q hq' hl)
  have hh := hg.physical i q ⟨⟨hu,hq.1.2.le⟩,Ioo_subset_Icc_self hq.2.1,hq.2.2⟩
  exact hh.1.congr hs (hg.reduced.smooth i).contDiffAt ((h.chart i).right q hq' hu)

theorem develop_actual [T2Space X] [Finite ι]
    (ha : a < 0) (hu : 0 < U) (hw : 0 < W) (hv : W < V)
    (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (ho : ∀ i, IsOpen (Z i)) (hi : ∀ i, Initial (B i) ν (r i) (Z i))
    (hk : ∀ i, IsCompact (closure (C.angle i).target))
    (hz : ∀ i, longLeg V (closure (C.angle i).target) ⊆ Z i)
    (hc : C.Covariant (fun i => formula (B i) ν) A U V)
    (hax : ∀ i j, ∀ q ∈ slab U V (C.overlap i j), q ∈ axes →
      r i q = transfer (C.change i j) (A i j) (r j) q)
    (hf : ∀ i, KnownSide (formula (B i) ν) (f i) (r i) a V (C.angle i).target)
    (he : ConsistentStrip C f A a 0 V)
    (hp : ∀ i, ∀ q ∈ strip a 0 V (C.common i i), Actual (B i) ν (f i) q) :
    ∃ b ∈ Ioo 0 U, ∃ g, Development C B ν r g A b W ∧ TwoSided C B ν f g A a b W := by
  obtain ⟨d,hd,u,hg⟩ := atlas hu hw hv hr ho hi hk hz hc hax
  exact ⟨d,hd,u,hg,paste_actual ha hd.1 hw hv.le hr hf he hp hg⟩

end NullPenrose.Characteristic.Goursat.Crossing
