module

public import NullPenrose.Restart.CornerStereoAngular
public import NullPenrose.Characteristic.LegSource

/-!
# Product background and the two complete source values

The product Christoffel symbols have only angular entries. The contraction
of a target first jet gives precisely the wave and Lorenz source values
in (E3), and the uncorrected contractions have the natural transformation
laws needed before extending their traces.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix

variable {i j k : Bool} {p : Spacetime}

open Pulse.Development
open RadialChart (Mat Index Event)


open GaugeData.Leg
open Finset

variable {u v : Index} {g g' : Spacetime → Mat} {a a' : Spacetime → Spacetime}

theorem Axes.block (hx : Axes u v) (p : Spacetime) : NullBlock u v (background p) := by
  refine ⟨hx.ne,background_unit p,background_symmetric p,?_,?_⟩ <;>
    intro r <;> rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases r <;> simp [background,RadialChart.metricTable]

theorem Axes.constant (hx : Axes u v) (p : Spacetime) (r s : Index) :
    RadialChart.pd u (fun q => background q r s) p = 0 := by
  have he (t : ℝ) : background (Function.update p u t) = background p := by
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [background]
  simp [RadialChart.pd,he]

theorem Axes.constant_row (hx : Axes u v) (p : Spacetime) (r s : Index) :
    RadialChart.pd r (fun q => background q u s) p = 0 := by
  simp [RadialChart.pd,fun z => (hx.block z).transverse s]

theorem Axes.constant_col (hx : Axes u v) (p : Spacetime) (r s : Index) :
    RadialChart.pd r (fun q => background q s u) p = 0 := by
  simp [RadialChart.pd,fun z => (hx.block z).symm.apply u s,
    fun z => (hx.block z).transverse s]

theorem Axes.upper (hx : Axes u v) (p : Spacetime) (r s : Index) :
    RadialChart.christoffel background p u r s = 0 := by
  simp only [RadialChart.christoffel,Matrix.of_apply]
  rw [(hx.block p).sum_u]
  simp [hx.flip.constant_row,hx.flip.constant]

theorem Axes.lower₁ (hx : Axes u v) (p : Spacetime) (r s : Index) :
    RadialChart.christoffel background p r u s = 0 := by
  simp [RadialChart.christoffel,hx.constant,hx.constant_row,hx.constant_col]

theorem Axes.lower₂ (hx : Axes u v) (p : Spacetime) (r s : Index) :
    RadialChart.christoffel background p r s u = 0 := by
  simp [RadialChart.christoffel,hx.constant,hx.constant_col]

theorem Axes.frame (hx : Axes u v) {B : GaugeData}
    (hB : B.D p = RadialChart.christoffel background p) :
    ProductFrame u v B p := by
  intro m k l hn
  rw [hB] at hn
  simp only [mem_screen]
  exact ⟨⟨fun e => hn (e.symm ▸ hx.upper p k l),fun e => hn (e.symm ▸ hx.flip.upper p k l)⟩,
    ⟨fun e => hn (e.symm ▸ hx.lower₁ p m l),fun e => hn (e.symm ▸ hx.flip.lower₁ p m l)⟩,
    ⟨fun e => hn (e.symm ▸ hx.lower₂ p m k),fun e => hn (e.symm ▸ hx.flip.lower₂ p m k)⟩⟩

theorem Sources.product (S : Stereo.Sources) (i : Bool) (hx : Axes u v)
    (p : Spacetime) : ProductFrame u v (S.data i) p := hx.frame rfl

/-- The product background with both prescribed source terms set to zero. -/
def bare : GaugeData where
  D := RadialChart.christoffel background
  h := fun _ => 0
  ψ := fun _ => 0
  hD := connection_smooth
  hh := contDiff_const
  hψ := contDiff_const

/-- Values prescribed by (E3) in terms of a target first jet. -/
def assigned (g : Spacetime → Mat) (a : Spacetime → Spacetime) (p : Spacetime) :
    Spacetime × ℝ := (bare.C g p,bare.Υ g a p)

theorem assigned_iff {B : GaugeData} (hB : B.D p = RadialChart.christoffel background p) :
    (B.h p,B.ψ p) = assigned g a p ↔ B.C g p = 0 ∧ B.Υ g a p = 0 := by
  simp only [assigned, GaugeData.C,GaugeData.waveGauge,GaugeData.Υ,GaugeData.lorenzGauge,
    GaugeData.Dg,GaugeData.Da,hB,bare,Pi.zero_apply,sub_zero,Prod.mk.injEq,
    funext_iff,sub_eq_zero]
  exact and_congr (forall_congr' fun _ => eq_comm) eq_comm

theorem Axes.prescription (hx : Axes u v) {B : GaugeData}
    (hB : B.D p = RadialChart.christoffel background p)
    (hL : BlockJet u v (g p) (pdM g p)) (hf : pdM g p u v v = 0) :
    Prescription u v B g a p ↔ (B.h p,B.ψ p) = assigned g a p := by
  rw [assigned_iff hB]
  have hP := hx.frame hB
  exact ⟨fun h => (sources_iff hL hP hf _ _).mp h.gauge,
    fun h => ⟨hL.toNullBlock,hP,hf,(sources_iff hL hP hf _ _).mpr h⟩⟩

theorem bare_change (h : p ∈ domain i j) : Rechart.Sources (Φ i j) bare bare p := by
  refine ⟨⟨background,background,change h,rfl,rfl⟩,?_,rfl⟩
  simp [bare,Rechart.pullOne]

theorem assigned_change (h : p ∈ domain i j)
    (hc : Rechart.Change (Φ i j) g g' p)
    (ha : ContDiffAt ℝ ∞ a p) (ha' : ContDiffAt ℝ ∞ a' (Φ i j p))
    (he : a =ᶠ[𝓝 p] Rechart.pullOne (Φ i j) a') :
    (assigned g a p).1 = Rechart.pullOne (Φ i j) (fun q => (assigned g' a' q).1) p ∧
      (assigned g a p).2 = (assigned g' a' (Φ i j p)).2 :=
  ⟨hc.wave (bare_change h),hc.lorenz (bare_change h)
    (fun k => (contDiffAt_pi.mp ha k).differentiableAt (by simp))
    (fun k => (contDiffAt_pi.mp ha' k).differentiableAt (by simp)) he⟩

theorem assigned_values (g : Spacetime → Mat) (a : Spacetime → Spacetime) :
    assigned g a = prescriptionValues bare g a := by
  funext p
  change _ = (bare.C g p + 0,bare.Υ g a p + 0)
  simp only [assigned,add_zero]

end NullPenrose.Characteristic.Goursat.Chart.Stereo
