module

public import NullPenrose.Characteristic.LegLow

/-!
# Smooth sources for a joint target jet on both characteristic legs
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

def givenJet (g : Coord → Mat) (a : Coord → Coord) (p : Coord) : FirstJet :=
  (p, g p, (g p)⁻¹, a p, pdM g p, pdA a p)

lemma smoothMatrix {f : Coord → Mat} (hf : matrixSmooth f) : ContDiff ℝ ∞ f := by
  let L : (Index → Coord) →ₗ[ℝ] Mat := {
    toFun := fun b => Matrix.of b
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hd : ContDiff ℝ ∞ (fun z i j => f z i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr (hf i)
  exact L.toContinuousLinearMap.contDiff.comp hd

lemma givenJet_smooth {g : Coord → Mat} {a : Coord → Coord} {p : Coord}
    (hg : matrixSmooth g) (ha : ContDiff ℝ ∞ a) (hu : IsUnit (g p)) :
    ContDiffAt ℝ ∞ (givenJet g a) p := by
  have hi : ContDiffAt ℝ ∞ (fun z => (g z)⁻¹) p := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℝ hu.unit).comp p (smoothMatrix hg).contDiffAt
  have hd : ContDiff ℝ ∞ (pdM g) :=
    contDiff_pi.mpr fun k => smoothMatrix (pdM_smooth hg k)
  have he : ContDiff ℝ ∞ (pdA a) :=
    smoothMatrix fun i j => pd_smooth (contDiff_pi.mp ha j) i
  exact contDiffAt_id.prodMk ((smoothMatrix hg).contDiffAt.prodMk
    (hi.prodMk (ha.contDiffAt.prodMk (hd.contDiffAt.prodMk he.contDiffAt))))

def prescriptionValues (B : GaugeData) (g : Coord → Mat) (a : Coord → Coord)
    (p : Coord) : Coord × ℝ :=
  (B.C g p + B.h p, B.Υ g a p + B.ψ p)

def gaugeAt (B : GaugeData) (q : FirstJet) : Coord × ℝ :=
  (B.waveGauge q.1 q.2.1 q.2.2.1 q.2.2.2.2.1,
    B.lorenzGauge q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2)

lemma gaugeAt_smooth (B : GaugeData) : ContDiff ℝ ∞ (gaugeAt B) :=
  (contDiff_pi.mpr (FirstJet.waveGauge_smooth B)).prodMk (FirstJet.lorenzGauge_smooth B)

lemma values_smooth (B : GaugeData) {g : Coord → Mat} {a : Coord → Coord} {p : Coord}
    (hg : matrixSmooth g) (ha : ContDiff ℝ ∞ a) (hu : IsUnit (g p)) :
    ContDiffAt ℝ ∞ (prescriptionValues B g a) p := by
  have hd := (gaugeAt_smooth B).contDiffAt.comp p (givenJet_smooth hg ha hu)
  exact (hd.fst.add B.hh.contDiffAt).prodMk (hd.snd.add B.hψ.contDiffAt)

variable {u v : Index} {B : GaugeData} {g : Coord → Mat} {a : Coord → Coord}
    {p : Coord} {Ω : Set Coord}

def withValues (B : GaugeData) (f : Coord → Coord × ℝ) (hf : ContDiff ℝ ∞ f) :
    GaugeData where
  D := B.D
  h p := (f p).1
  ψ p := (f p).2
  hD := B.hD
  hh := hf.fst
  hψ := hf.snd

lemma withValues_zero {f : Coord → Coord × ℝ} (hf : ContDiff ℝ ∞ f)
    (h : f p = prescriptionValues B g a p) :
    (withValues B f hf).C g p = 0 ∧ (withValues B f hf).Υ g a p = 0 := by
  constructor
  · funext i
    simp only [C, waveGauge, Dg, withValues, h, prescriptionValues, Pi.add_apply, Pi.zero_apply]
    ring
  · simp only [Υ, lorenzGauge, Da, withValues, h, prescriptionValues]
    ring

theorem source_extension (B : GaugeData) (hg : matrixSmooth g) (ha : ContDiff ℝ ∞ a)
    (hc : IsClosed Ω) (hn : ∀ z ∈ Ω, IsUnit (g z)) :
    ∃ f : Coord → Coord × ℝ, ContDiff ℝ ∞ f ∧ EqOn f (prescriptionValues B g a) Ω := by
  let U := {z | IsUnit (g z)}
  have ho : IsOpen U := by
    simp only [U, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact isOpen_ne_fun (smoothMatrix hg).continuous.matrix_det continuous_const
  obtain ⟨V,hV,h₁,h₂⟩ := normal_exists_closure_subset hc ho (fun z hz => hn z hz)
  obtain ⟨χ,hχ,_,hχV,hχ₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hc h₁
  refine ⟨fun z => χ z • prescriptionValues B g a z,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ closure V
    · exact (hχ.contDiffAt (x := z)).smul (values_smooth B hg ha (h₂ hz))
    · refine (contDiffAt_const (c := (0:Coord × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with y hy
      have he : χ y = 0 := by
        apply Function.notMem_support.mp
        rw [hχV]
        exact fun h => hy (subset_closure h)
      rw [he, zero_smul]
  · intro z hz
    dsimp only
    rw [(hχ₁ _).mp hz, one_smul]

/-- One pair of smooth global source fields works simultaneously on both
legs. The closed set may be their union, and need not be bounded in the
angular coordinates. Full agreement of the target fields removes any
choice of source at the corner. -/
theorem prescribe (B : GaugeData) (hg : matrixSmooth g) (ha : ContDiff ℝ ∞ a)
    (hc : IsClosed Ω) (hn : ∀ z ∈ Ω, IsUnit (g z)) :
    ∃ B' : GaugeData, B'.D = B.D ∧
      ∀ u v z, z ∈ Ω → BlockJet u v (g z) (pdM g z) → ProductFrame u v B z →
        pdM g z u v v = 0 → Prescription u v B' g a z := by
  obtain ⟨f,hf,he⟩ := source_extension B hg ha hc hn
  refine ⟨withValues B f hf, rfl, ?_⟩
  intro u v z hz L P h
  have P' : ProductFrame u v (withValues B f hf) z := P
  exact ⟨L.toNullBlock, P', h, (sources_iff L P' h _ _).mpr (withValues_zero hf (he hz))⟩

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
