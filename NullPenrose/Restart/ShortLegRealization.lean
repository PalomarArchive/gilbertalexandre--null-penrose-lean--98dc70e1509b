module

public import NullPenrose.Restart.ShortLegMatch
public import NullPenrose.Restart.ShortLegOverlap
public import NullPenrose.Restart.CompanionStrip
public import NullPenrose.Restart.CornerOpticalAtlas

/-!
# Physical development from the radial leg and its companion

The fixed stereographic discs lie strictly inside a compact angular
window where a common incoming lifespan exists. The long interval may
have any positive finite length.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg
open NullPenrose.Characteristic.Goursat.Chart
open Stereo

variable {i j : Bool} {p : Coord}

open NullPenrose.Characteristic.Goursat
open Einstein
open Transverse (slab)

namespace LongLeg.Data

variable (D : Data)

def outgoing (i : Bool) := encodeField (D.metric i) (D.potential i) (D.symmetric i)

def incoming (i : Bool) :=
  encodeField (D.companionMetric i) (D.companionPotential i) ((D.seed i).screen D.ν).symm

/-- Physical development of the prescribed data on the closed long slab,
including the incoming and outgoing first jets fixed on the two faces. -/
structure Developed (d V : ℝ) (S : Stereo.Sources) (f w : Bool → Slice → Value) : Prop where
  physical : Einstein.Development Stereo.cover S.data D.ν f w Stereo.action d V
  outgoing : ∀ i, ∀ q ∈ slab d V (Stereo.cover.common i i), q.1 = 0 →
    SolvedJet (S.data i) D.ν .u (D.outgoing i) (w i) q
  incoming : ∀ i, ∀ q ∈ slab d V (Stereo.cover.common i i), q.2.1 = 0 →
    SolvedJet (S.data i) D.ν .v (D.incoming i) (w i) q

theorem realize_of_traces {V : ℝ} (hV : 0 < V)
    (hl : ∀ O, Traces 0 1 O D.companionMetric D.companionPotential) :
    ∃ d > 0, ∃ S f w, D.Developed d V S f w := by
  let W : Set Plane := ball 0 3
  have hw : IsOpen W := isOpen_ball
  have hc : IsCompact (closure W) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have ht (i : Bool) : closure (Stereo.cover.angle i).target ⊆ W :=
    closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by norm_num : (2:ℝ) < 3))
  obtain ⟨O,ho,h₀,R,eR⟩ := Companion.Seed.strip D.seed D.ν hw hc ht
  obtain ⟨l,r,hr,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds h₀)
  obtain ⟨U,hU,hur⟩ := exists_between hr.2
  have hP : Icc 0 U ⊆ O := (Icc_subset_Ioo hr.1 hur).trans he
  obtain ⟨d,hd,S,f,w,h⟩ := Stereo.was_realized (D.patch hw ht) R D.traces (hl O)
    (D.companion_compatible hw) (D.equations W) eR D.positive_screen D.companion_positive
    hV (show V < V + 1 by linarith) (D.interval_contains _) hU hP
  exact ⟨d,hd.1,S,f,w,h.physical,fun i q hq hu => h.fixed i q hq .u hu,
    fun i q hq hv => h.fixed i q hq .v hv⟩

end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
