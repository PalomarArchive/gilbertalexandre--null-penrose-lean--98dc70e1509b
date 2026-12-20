module

public import NullPenrose.Restart.CornerSeedSlab

/-!
# Two-sided development from one normalized null constraint datum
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

open Chart.Einstein Chart.Stereo Chart.Stereo.Global

variable {ν U V d E : ℝ} {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily}
    {A T : PotentialFamily} {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {S : Stereo.Sources} {r w : Bool → Slice → Value}

variable {l u : Stereo.Sphere → ℝ} {I : Set ℝ} {a : ℝ}


variable {K : MetricFamily} {η : PotentialFamily}

theorem window_of_first (h : Seed.FirstSlab ν U V G K A η w)
    (hl : Factor l) (hu : Factor u) (hi : IsOpen I) (h0 : 0 ∈ I)
    (hf : Fits a V I l u) (hr : PrescribedReadings G a l u) :
    Window ν U V I w (reversed w a l u) := by
  apply h.old.of_torsion hl hu hi h0 hf
  apply torsion_of_cores h.old.coherent (fun i x => h.old.directed hl hu hf i (z := (0,x)) h0)
  intro i x hx y
  obtain ⟨B,ρ,hR⟩ := hr i x hx
  have hv : oldCut a (localFactor l i) x ∈ Icc 0 V := by
    have ht := hf 0 h0 (Stereo.point i x)
    rw [zero_mul,sub_zero] at ht
    exact Ioo_subset_Icc_self ht
  let q : Slice := (0,oldCut a (localFactor l i) x,x)
  have ht := h.reads i (toChart q) rfl hv (by rw [from_to];exact hx)
  have hp : (reversed w a l u i).point (0,x) = toChart q := by
    simp only [reversed,leg,Graph.point,height,zero_mul,sub_zero,q]
  refine h.old.torsion_zero (B := B) (ρ := ρ) hl hu h0 hf i x ?_ y
  rw [hp,ht.metric]
  refine ⟨fun i hi j hj => ?_,fun y => ?_,hR.upper⟩
  · rw [ht.tangent 0 (by decide)]
    exact hR.firstForm i hi j hj
  refine Eq.trans ?_ (hR.connection y)
  exact Finset.sum_congr rfl fun i hi => by rw [ht.connection i (mem_screen.mp hi).1]

theorem first_with_vacuum {V' : ℝ} (h : Seed.Long ν O G A) (k : Seed.Free G K η)
    (hv : 0 < V) (ht : V < V') (ho : Icc 0 V' ⊆ O) :
    ∃ U w, Seed.FirstSlab ν U V G K A η w ∧
      (A = 0 → η = 0 → ∀ i q, (w i q).2 = 0) := by
  by_cases hz : A = 0 ∧ η = 0
  · obtain ⟨rfl,rfl⟩ := hz
    obtain ⟨U,w,hw,hh⟩ := h.first_vacuum k hv ht ho
    exact ⟨U,w,hw,fun _ _ => hh⟩
  obtain ⟨U,w,hw⟩ := h.first k hv ht ho
  exact ⟨U,w,hw,fun e f => (hz ⟨e,f⟩).elim⟩

theorem extend_with_vacuum {B : Bool → LegJet Spacetime} {V' H : ℝ}
    (h : Window ν U H I w B) (hV : 0 < V) (hv' : V < V') (hI : Icc 0 V' ⊆ I) :
    ∃ y b d, Extended w B ν V V' I y b d ∧
      ((∀ i q, (w i q).2 = 0) → VacuumRegion ν b d V y) := by
  by_cases hz : ∀ i q, (w i q).2 = 0
  · obtain ⟨y,b,d,he,h₀⟩ := h.extend_zero hV hv' hI (fun i q _ _ => hz i q)
    have hv : vacuum w = w := by
      funext i q
      exact Prod.ext rfl (hz i q).symm
    rw [hv] at he
    exact ⟨y,b,d,he,fun _ => h₀⟩
  obtain ⟨y,b,d,he⟩ := h.extend hV hv' hI
  exact ⟨y,b,d,he,fun hh => (hz hh).elim⟩

/-- Two-sided development from one normalized long leg. The initial
trace-free shear and radiative one-form are arbitrary smooth transverse
data. The prescribed scales can be independent functions on the sphere. -/
theorem normalized (h : Seed.Long ν O G A) (k : Seed.Free G K η)
    (hl : Factor l) (hu : Factor u) (ha : 0 < a) (hd : 0 < d)
    (h₁ : a * oscillation l < E) (h₂ : d * oscillation u < a)
    (hO : Ico 0 (E / upper l) ⊆ O) (hr : PrescribedReadings G a l u) :
    ∃ U H₁ H₂ V₁ V₂ w y b e, Margins a d E l u H₁ H₂ V₁ V₂ ∧
      0 < V₁ ∧ Seed.FirstSlab ν U H₁ G K A η w ∧
      Window ν U H₁ (common a H₁ l u) w (reversed w a l u) ∧
      Extended w (reversed w a l u) ν V₁ V₂ (common a H₁ l u) y b e ∧
      (A = 0 → η = 0 → (∀ i q, (w i q).2 = 0) ∧ VacuumRegion ν b e V₁ y) := by
  obtain ⟨H₁,H₂,V₁,V₂,hM⟩ := margins hl hu h₁ h₂
  have ho : Icc 0 H₂ ⊆ O := fun _ ht =>
    hO ⟨ht.1,ht.2.trans_lt hM.lower_slab⟩
  obtain ⟨U,w,hw,hz⟩ := first_with_vacuum h k (hM.old_height hl ha) hM.old_extra ho
  have hs := window_of_first hw hl hu (common_open a H₁ l u) (common_zero hl hu ha hM.old)
    (common_fits hl hu ha hM.old) hr
  have hv := hM.new_height hu hd
  obtain ⟨y,b,e,he,hy⟩ := extend_with_vacuum hs hv hM.new_extra (hM.contains hl hu ha)
  exact ⟨U,H₁,H₂,V₁,V₂,w,y,b,e,hM,hv,hw,hs,he,fun hA hη =>
    ⟨hz hA hη,hy (hz hA hη)⟩⟩

end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
