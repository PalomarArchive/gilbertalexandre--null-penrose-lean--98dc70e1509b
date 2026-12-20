module

public import NullPenrose.Restart.CornerSeedInitial
public import NullPenrose.Restart.CornerTwoScale

/-!
# Recovery of expansion and corner radiation from the characteristic solution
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

namespace Seed

open NullPenrose.Curvature (jacMat pullMetric)
open GaugeData.Leg
open Continuation (angularPart)
open scoped Matrix.Norms.Operator

variable {K : MetricFamily} {E : PotentialFamily} {p : Spacetime} {r s : Index}
    {g : Spacetime → Mat} {a : Spacetime → Spacetime}


variable {S : Stereo.Sources} {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {f w : Bool → Slice → Value} {d : ℝ}

/-- The metric and potential values give the angular data. The normal
connection, incoming expansion and electric component use transverse jets. -/
structure Readings (G K : MetricFamily) (A E : PotentialFamily)
    (w : Bool → Slice → Value) (i : Bool) (p : Spacetime) : Prop where
  metric : Einstein.metric (w i) p = G i p
  potential : Einstein.potential (w i) p = A i p
  tangent : ∀ r : Index, r ≠ 1 → pdM (Einstein.metric (w i)) p r = pdM (G i) p r
  gauge : ∀ r : Index, r ≠ 1 → ∀ s, pdA (Einstein.potential (w i)) p r s = pdA (A i) p r s
  connection : ∀ r : Index, r ≠ 1 → pdM (Einstein.metric (w i)) p 1 0 r = pdM (G i) p 1 0 r
  expansion : GaugeData.Leg.expansion 1 0 (G i p) (pdM (Einstein.metric (w i)) p) 1 =
    GaugeData.Leg.expansion 1 0 (G i p) (pdM (G i) p) 1
  electric : exterior (Einstein.potential (w i)) p 0 1 = exterior (A i) p 0 1
  shear : p 0 = 0 → ∀ r ∈ screen 1 0, ∀ s ∈ screen 1 0,
    pdM (Einstein.metric (w i)) p 1 r s =
      2 * K i p r s + GaugeData.Leg.expansion 1 0 (G i p) (pdM (G i) p) 1 * G i p r s
  radiation : p 0 = 0 → ∀ r ∈ screen 1 0,
    exterior (Einstein.potential (w i)) p 1 r = E i p r

theorem expansion_eq {B : GaugeData} {g g₀ : Spacetime → Mat}
    (hg : ∀ q, (g q).IsSymm)
    (hc : B.C g p = 0) (hb : BlockJet 1 0 (g₀ p) (pdM g₀ p))
    (hm : g p = g₀ p) (hd : ∀ r, r ≠ 1 → pdM g p r = pdM g₀ p r)
    (hh : B.h p 1 = -expansion 1 0 (g₀ p) (pdM g₀ p) 1)
    (hf : ProductFrame 1 0 B p) :
    expansion 1 0 (g₀ p) (pdM g p) 1 = expansion 1 0 (g₀ p) (pdM g₀ p) 1 := by
  have h : BlockJet 1 0 (g₀ p) (pdM g p) := by
    refine ⟨hb.toNullBlock,?_,?_,?_⟩
    · intro k
      ext r s
      change RadialChart.pd _ (fun z => g z s r) _ = RadialChart.pd _ (fun z => g z r s) _
      simp_rw [(fun z => (hg z).apply r s)]
    · intro k hk s
      rw [hd k hk,hb.along_u k hk]
    intro k hk s
    rw [hd k hk,hb.along_v k hk]
  have he := congrFun hc 1
  rw [GaugeData.C,hm,h.transverseGauge hf,hh,Pi.zero_apply] at he
  exact neg_injective (sub_eq_zero.mp he)

theorem normal_derivative (h : Long ν O G A) (i : Bool)
    (ht : p 0 = 0) (hu : p 1 = 0) (hr : r ∈ screen 1 0) : pdA (A i) p r 1 = 0 := by
  have he : (fun t => A i (update p r t) 1) = fun _ => 0 := by
    funext t
    exact h.normal i _ ((update_of_ne (mem_screen.mp hr).2.symm _ _).trans ht)
      ((update_of_ne (mem_screen.mp hr).1.symm _ _).trans hu)
  simp only [pdA,of_apply,RadialChart.pd,he,_root_.deriv_const]

def GaugeOn (S : Stereo.Sources) (G : MetricFamily) (V : ℝ) :=
  ∀ i (p : Spacetime), p 1 = 0 → p 0 ∈ Icc 0 V → (fromChart p).2.2 ∈ cover.common i i →
    S.h i p 1 = -expansion 1 0 (G i p) (pdM (G i) p) 1

theorem targets_gauge (h : ∀ i, Targets (S.data i) ν (paired L R i) Z)
    (hU : 0 ≤ U) (hc : ∀ i, slab U V (closure (cover.angle i).target) ⊆ Z) :
    GaugeOn S G V := by
  intro i p hu hv hx
  have hp : p ∈ axisSection 1 Z := ⟨hu,hc i ⟨by
    change p 1 ∈ Icc 0 U
    rw [hu]; exact left_mem_Icc.mpr hU,hv,subset_closure (cover.common_subset i i hx).1⟩⟩
  have he := (((h i).leg .u).prescription p hp).gauge.transverse
  simp only [paired,LegPatch.fields,metric_encode,Face.n] at he
  exact he

theorem recover (h : Long ν O G A) (hm : Matched D G H K A T E)
    (hs : GaugeOn S G V) (ho : Icc 0 V ⊆ O)
    (hw : Realized L R ν U V S f w) (hU : 0 < U) (hV : 0 < V)
    (hu : p 1 = 0) (hv : p 0 ∈ Icc 0 V) (hx : (fromChart p).2.2 ∈ cover.common i i) :
    Readings G K A E (Global.globalField w) i p := by
  have hq : fromChart p ∈ slab U V (cover.common i i) := ⟨by
    change p 1 ∈ Icc 0 U
    rw [hu]; exact left_mem_Icc.mpr hU.le,hv,hx⟩
  have hf := Global.globalField_fixed hw hU hV hq .u (by rw [to_from]; exact hu)
  have hg := hf.metric
  have ha := hf.potential
  have hd := hf.tangent
  have he := hf.form
  have ht := hf.shift
  have hk := hf.electric
  simp only [paired,LegPatch.fields,metric_encode,potential_encode,Face.t,Face.n,
    Face.opposite,to_from] at hg ha hd he ht hk

  have hi := L.covers i (subset_closure (cover.common_subset i i hx).1)
  refine ⟨hg,ha,hd,he,ht,?_,?_,?_,?_⟩
  · have hwave := (Global.globalField_actual hw.physical hU hV hq).wave
    rw [to_from] at hwave
    exact expansion_eq (fun _ => metric_symm _) hwave (L.jet i ⟨hu,ho hv,hi⟩)
      hg hd (hs i p hu hv hx) (L.axes.frame rfl)
  · rw [exterior_eq,exterior_eq]
    simp only [Matrix.sub_apply,Matrix.transpose_apply,hk,he 0 (by decide)]
  · intro hz r hr s hsr
    have hh := (Global.globalField_fixed hw hU hV hq .v (by rw [to_from]; exact hz)).tangent
      1 (by decide)
    simp only [paired,LegPatch.fields,metric_encode,to_from] at hh
    rw [hh,hm.shear i p hz hu hi r hr s hsr]
  intro hz r hr
  have hh := (Global.globalField_fixed hw hU hV hq .v (by rw [to_from]; exact hz)).form
    1 (by decide) r
  simp only [paired,LegPatch.fields,potential_encode,to_from] at hh
  rw [exterior_eq,Matrix.sub_apply,Matrix.transpose_apply,hh,he r (mem_screen.mp hr).1,
    hm.radiation i p hz hu hi r hr,normal_derivative h i hz hu hr,sub_zero]

theorem realize_legs (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hL : Traces 1 0 O G A) (hR : Traces 0 1 P H T) (hm : Compatible D G H A T)
    (eL : DataEquations 1 0 ν O D G A) (eR : DataEquations 0 1 ν P D H T)
    (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (hV : 0 < V') (ht : V' < V) (hO : Icc 0 V ⊆ O)
    (hU : 0 < U) (hP : Icc 0 U ⊆ P) :
    ∃ d ∈ Ioo 0 U, ∃ S f w, Realized L R ν d V' S f w ∧ GaugeOn S G V' := by
  obtain ⟨S,Z,ho,_,hc,hh⟩ :=
    stereo_pair L R pL pR hL hR hm eL eR (hV.trans ht).le hO hU.le hP
  choose W f hw hf he using fun i =>
    (hh i).prepare hU.le (hV.trans ht).le (target_compact i) ho (hc i)
  have hp : Prepared L R ν U V S f W := by
    refine ⟨fun i => (hw i).opened,fun i => (hw i).cover,hf,he,?_⟩
    apply axis_transfer L R hL hR hO hP
    intro i q hq
    have hi := (hw i).cover (shrink_slab le_rfl le_rfl subset_closure hq)
    exact ⟨fun hu => ((hf i).axis .u q hi hu).value,
      fun hv => ((hf i).axis .v q hi hv).value⟩
  obtain ⟨d,hd,w,h⟩ := hp.solve hU hV ht
  exact ⟨d,hd,S,f,w,h,fun i p hu hv =>
    targets_gauge hh hU.le hc i p hu (Icc_subset_Icc_right ht.le hv)⟩

theorem realize_vacuum (L : LegPatch 1 0 O D G 0) (R : LegPatch 0 1 P D H 0)
    (hL : Traces 1 0 O G 0) (hR : Traces 0 1 P H 0) (hm : Compatible D G H 0 0)
    (eL : DataEquations 1 0 ν O D G 0) (eR : DataEquations 0 1 ν P D H 0)
    (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (hV : 0 < V') (ht : V' < V) (hO : Icc 0 V ⊆ O)
    (hU : 0 < U) (hP : Icc 0 U ⊆ P) :
    ∃ d ∈ Ioo 0 U, ∃ S f w, Realized L R ν d V' S f w ∧
      GaugeOn S G V' ∧ ∀ i, ∀ q ∈ slab d V' (cover.common i i), (w i q).2 = 0 := by
  obtain ⟨S,Z,ho,_,hc,ht'⟩ := stereo_pair L R pL pR hL hR hm eL eR
    (hV.trans ht).le hO hU.le hP
  obtain ⟨f,W,h⟩ := Vacuum.prepare hL hR (hV.trans ht).le hO hU.le hP ho hc ht'
  obtain ⟨d,hd,w,hw,hz⟩ := Vacuum.solve h rfl hU hV ht
  exact ⟨d,hd,S.homogeneous,f,w,hw,
    (fun i p hu hv => targets_gauge ht' hU.le hc i p hu (Icc_subset_Icc_right ht.le hv)),hz⟩

end Seed

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
