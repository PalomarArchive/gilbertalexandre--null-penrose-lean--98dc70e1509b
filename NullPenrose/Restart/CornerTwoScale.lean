module

public import NullPenrose.Restart.CornerActualLegPrepared
public import NullPenrose.Restart.CornerVacuumWindow

/-!
# Two independent affine changes and a common open development
-/

@[expose] public section

set_option autoImplicit false

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff
open Transverse Chart Chart.TransverseFamily Chart.Einstein Chart.Stereo Matrix
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat)
open scoped Matrix.Norms.Operator

variable {ν W H a b d V V' : ℝ} {O J I : Set ℝ} {D : Set Plane}
    {G : MetricFamily} {A : PotentialFamily} {χ : Bool → Spacetime → Spacetime}
    {w : Bool → Slice → Value} {L : Bool → LegJet Spacetime}

/-- A geometric neighborhood with its transition back to the old
development. The signed interval, the angular windows and the two
chartwise transition maps are produced here. -/
def Extended (w : Bool → Slice → Value) (L : Bool → LegJet Spacetime)
    (ν V V' : ℝ) (I : Set ℝ) (y : Bool → Slice → Value) (b d : ℝ) : Prop :=
  ∃ a O J D G A χ, Icc 0 V' ⊆ O ∧ O ⊆ I ∧
    ∃ h : Normalized w L ν a O J D G A χ,
      b ∈ Ioo a 0 ∧ 0 < d ∧ Collared h.long ν b d V y

theorem Window.extend (h : Window ν W H I w L)
    (hV : 0 < V) (hv' : V < V') (hI : Icc 0 V' ⊆ I) :
    ∃ y b d, Extended w L ν V V' I y b d := by
  obtain ⟨a,O,J,D,G,A,χ,hO,hi,hN⟩ := h.normalize (hV.trans hv') hI
  obtain ⟨b,hb,d,hd,y,hy⟩ := hN.cross hV hv' hO
  exact ⟨y,b,d,a,O,J,D,G,A,χ,hO,hi,hN,hb,hd,hy⟩

/-- In vacuum, every point of the open neighborhood satisfies the bare
Einstein equation and carries a vanishing Maxwell two-form. -/
def VacuumRegion (ν b d V : ℝ) (y : Bool → Slice → Value) :=
  ∀ i, ∀ q ∈ collar b d V univ,
    (y i q).2 = 0 ∧ exterior (potential (y i)) (toChart q) = 0 ∧
      RadialChart.ricci (metric (y i)) (toChart q) =
        (-3*ν) • metric (y i) (toChart q)

theorem Window.extend_zero (h : Window ν W H I w L)
    (hV : 0 < V) (hv' : V < V') (hI : Icc 0 V' ⊆ I)
    (hz : ∀ i q, q.1 ∈ Icc 0 W → q.2.1 ∈ Icc 0 H → (w i q).2 = 0) :
    ∃ y b d, Extended (vacuum w) L ν V V' I y b d ∧ VacuumRegion ν b d V y := by
  obtain ⟨a,O,J,D,G,χ,hO,hi,hN⟩ :=
    (h.project hz).normalize_zero (hV.trans hv') hI (fun _ _ => rfl)
  obtain ⟨b,hb,d,hd,y,hy,hz'⟩ := hN.cross_zero hV hv' hO
  exact ⟨y,b,d,⟨a,O,J,D,G,0,χ,hO,hi,hN,hb,hd,hy⟩,
    fun i _ hq => ⟨hz' i _ hq,Vacuum.vacuum_collar hy hz' i hq⟩⟩

variable {y : Bool → Slice → Value}

theorem Extended.physical (h : Extended w L ν V V' I y b d) :
    b < 0 ∧ 0 < d ∧ Global.Coherent y ∧
      ∀ i, ∀ q ∈ collar b d V univ,
        ContDiffAt ℝ ∞ (y i) q ∧ Global.Physical ν (y i) q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb,hd,hc⟩ := h
  exact ⟨hb.2,hd,hc.coherent,fun i q hq => ⟨hc.smooth i q hq,hc.physical i q hq⟩⟩


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper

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

open Chart.Einstein Chart.Stereo Chart.Stereo.Global

variable {ν U V d E : ℝ} {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily}
    {A T : PotentialFamily} {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {S : Stereo.Sources} {r w : Bool → Slice → Value}

variable {l u : Stereo.Sphere → ℝ} {I : Set ℝ} {a : ℝ}

/-- Two finite slabs from the prescribed optical targets. Both boosts can
vary in angle. Their oscillation bounds ensure the whole segment lies
strictly inside the signed continuation. -/
theorem two_scale (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hL : Traces 1 0 O G A) (hR : Traces 0 1 P H T) (hm : Stereo.Compatible D G H A T)
    (eL : DataEquations 1 0 ν O D G A) (eR : DataEquations 0 1 ν P D H T)
    (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (hl : Factor l) (hu : Factor u) (ha : 0 < a) (hd : 0 < d)
    (h₁ : a * oscillation l < E) (h₂ : d * oscillation u < a)
    (hO : Ico 0 (E / upper l) ⊆ O) (hU : 0 < U) (hP : Icc 0 U ⊆ P)
    (hr : PrescribedReadings G a l u) :
    ∃ H₁ H₂ V₁ V₂, Margins a d E l u H₁ H₂ V₁ V₂ ∧
      0 < V₁ ∧ Icc 0 V₂ ⊆ common a H₁ l u ∧
      ∃ W ∈ Ioo 0 U, ∃ S f w,
        Realized L R ν W H₁ S f w ∧
        ∃ y b e, Extended (globalField w) (reversed (globalField w) a l u) ν V₁ V₂
          (common a H₁ l u) y b e := by
  obtain ⟨H₁,H₂,V₁,V₂,hM,hV₁,hi,W,hW,S,f,w,hw,hw'⟩ :=
    window_from_pair L R hL hR hm eL eR pL pR hl hu ha hd h₁ h₂ hO hU hP hr
  exact ⟨H₁,H₂,V₁,V₂,hM,hV₁,hi,W,hW,S,f,w,hw,hw'.extend hV₁ hM.new_extra hi⟩

/-- Vacuum data need no electromagnetic unknown on either side. -/
theorem two_scale_vacuum (L : LegPatch 1 0 O D G 0) (R : LegPatch 0 1 P D H 0)
    (hL : Traces 1 0 O G 0) (hR : Traces 0 1 P H 0) (hm : Stereo.Compatible D G H 0 0)
    (eL : DataEquations 1 0 ν O D G 0) (eR : DataEquations 0 1 ν P D H 0)
    (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (hl : Factor l) (hu : Factor u) (ha : 0 < a) (hd : 0 < d)
    (h₁ : a * oscillation l < E) (h₂ : d * oscillation u < a)
    (hO : Ico 0 (E / upper l) ⊆ O) (hU : 0 < U) (hP : Icc 0 U ⊆ P)
    (hr : PrescribedReadings G a l u) :
    ∃ H₁ H₂ V₁ V₂, Margins a d E l u H₁ H₂ V₁ V₂ ∧
      0 < V₁ ∧ Icc 0 V₂ ⊆ common a H₁ l u ∧
      ∃ W ∈ Ioo 0 U, ∃ S f w,
        Realized L R ν W H₁ S f w ∧
        (∀ i q, q.1 ∈ Icc 0 W → q.2.1 ∈ Icc 0 H₁ → (globalField w i q).2 = 0) ∧
        ∃ y b e, Extended (vacuum (globalField w)) (reversed (globalField w) a l u)
          ν V₁ V₂ (common a H₁ l u) y b e ∧ VacuumRegion ν b e V₁ y := by
  obtain ⟨H₁,H₂,V₁,V₂,hM⟩ := margins hl hu h₁ h₂
  have hH := hM.old_height hl ha
  have ho : Icc 0 H₂ ⊆ O := fun _ ht =>
    hO ⟨ht.1,ht.2.trans_lt hM.lower_slab⟩
  obtain ⟨W,hW,S,f,w,hw,hz⟩ :=
    Vacuum.realized L R hL hR hm eL eR pL pR hH hM.old_extra ho hU hP
  have hW' := window hw hW.1 hH (Subset.trans (Icc_subset_Icc_right hM.old_extra.le) ho)
    pL eL hl hu (common_open a H₁ l u) (common_zero hl hu ha hM.old)
    (common_fits hl hu ha hM.old) hr
  have h₀ (i) (q : Slice) := Vacuum.angular_zero hw.physical.overlap hz i (q := q)
  have hv := hM.new_height hu hd
  have hi := hM.contains hl hu ha
  exact ⟨H₁,H₂,V₁,V₂,hM,hv,hi,W,hW,S,f,w,hw,h₀,hW'.extend_zero hv hM.new_extra hi h₀⟩

end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
