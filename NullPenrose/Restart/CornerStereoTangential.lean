module

public import NullPenrose.Restart.CornerStereoFreeze

/-!
# Gauge covariance from the initial traces

It suffices that the two fields agree geometrically on the leg, the
transverse expansion and electric field are scalars, and the mixed
target is a covector on the screen. No transverse pullback identity
for the auxiliary metric or potential is used.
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

/-- The prescribed transverse data. The transverse expansion and electric
field are scalars. The mixed component represents twice the target
normal connection in this gauge. -/
structure TransverseData (u v : Index) (i j : Bool) (g g' : Spacetime → Mat)
    (a a' : Spacetime → Spacetime) (p : Spacetime) : Prop where
  expansion_eq : expansion u v (g p) (pdM g p) u =
    expansion u v (g' (Φ i j p)) (pdM g' (Φ i j p)) u
  mixed_eq : ∀ r ∈ screen u v, pdM g p u v r =
    ∑ s, jacMat (Φ i j) p s r * pdM g' (Φ i j p) u v s
  electric_eq : electric u v (pdA a p) = electric u v (pdA a' (Φ i j p))

theorem OnPlane.generator_expansion (he : OnPlane u i j g g' a a' p)
    (hx : Axes u v) (h : p ∈ domain i j) (hu : p u = 0)
    (hm : matrixSmooth g) (hm' : matrixSmooth g')
    (hg : NullBlock u v (g p)) (hg' : NullBlock u v (g' (Φ i j p))) :
    expansion u v (g p) (pdM g p) v =
      expansion u v (g' (Φ i j p)) (pdM g' (Φ i j p)) v := by
  have hm₀ : g p = Rechart.pull (jacMat (Φ i j) p) (g' (Φ i j p)) :=
    (he.self_of_nhds hu).1
  rw [expansion,expansion,he.generator_metric hx h hu hm hm']
  exact congrArg (· / 2) (hx.trace h hg hg' hm₀ _)

theorem TransverseData.natural (ht : TransverseData u v i j g g' a a' p)
    (he : OnPlane u i j g g' a a' p)
    (hx : Axes u v) (h : p ∈ domain i j) (hu : p u = 0)
    (hm : matrixSmooth g) (hm' : matrixSmooth g') (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a')
    {B B' : GaugeData} (hB : B.D p = RadialChart.christoffel background p)
    (hB' : B'.D (Φ i j p) = RadialChart.christoffel background (Φ i j p))
    (hl : Prescription u v B g a p) (hr : Prescription u v B' g' a' (Φ i j p)) :
    B.h p = Rechart.pullOne (Φ i j) B'.h p ∧ B.ψ p = B'.ψ (Φ i j p) := by
  constructor
  · funext r
    by_cases hr₁ : r = u
    · rw [hr₁,hx.pull_one h,hl.gauge.transverse,hr.gauge.transverse,ht.expansion_eq]
    by_cases hr₂ : r = v
    · rw [hr₂,hx.flip.pull_one h,hl.gauge.generator,hr.gauge.generator,
        he.generator_expansion hx h hu hm hm' hl.block hr.block]
    have hr₃ := mem_screen.mpr ⟨hr₁,hr₂⟩
    rw [hl.gauge.angular r hr₃,Rechart.pullOne_apply,
      he.angular hx h hu hm hm' hl.block hr.block hB hB' hr₃,
      ht.mixed_eq r hr₃,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s ∈ screen u v
    · rw [hr.gauge.angular s hs,mul_sub]
    · simp [hx.jac_angular i j p hr₃ hs]
  · rw [hl.gauge.scalar,hr.gauge.scalar,ht.electric_eq,he.generator_form hx h hu,
      he.divergence hx h hu ha ha' hl.block hr.block hB hB']

theorem TransverseData.assigned_change (ht : TransverseData u v i j g g' a a' p)
    (he : OnPlane u i j g g' a a' p)
    (hx : Axes u v) (h : p ∈ domain i j) (hu : p u = 0)
    (hm : matrixSmooth g) (hm' : matrixSmooth g') (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a')
    (hl : BlockJet u v (g p) (pdM g p))
    (hr : BlockJet u v (g' (Φ i j p)) (pdM g' (Φ i j p)))
    (hf : pdM g p u v v = 0) (hf' : pdM g' (Φ i j p) u v v = 0) :
    (assigned g a p).1 = Rechart.pullOne (Φ i j) (fun q => (assigned g' a' q).1) p ∧
      (assigned g a p).2 = (assigned g' a' (Φ i j p)).2 :=
  ht.natural he hx h hu hm hm' ha ha'
    (B := pinned (assigned g a p)) (B' := pinned (assigned g' a' (Φ i j p))) rfl rfl
    (assigned_prescription hx hl hf a) (assigned_prescription hx hr hf' a')

theorem TransverseData.of_germ (hx : Axes u v) (h : p ∈ domain i j)
    (hm : matrixSmooth g) (hm' : matrixSmooth g')
    (hg : NullBlock u v (g p)) (hg' : NullBlock u v (g' (Φ i j p)))
    (he : g =ᶠ[𝓝 p] pullMetric (Φ i j) g') (ha : a =ᶠ[𝓝 p] Rechart.pullOne (Φ i j) a') :
    TransverseData u v i j g g' a a' p := by
  have hd := hx.pdM_eq h hm hm' he
  have hm₀ : g p = Rechart.pull (jacMat (Φ i j) p) (g' (Φ i j p)) := he.self_of_nhds
  constructor
  · rw [expansion,expansion,hd]
    exact congrArg (· / 2) (hx.trace h hg hg' hm₀ _)
  · intro r _
    simp [hd,Rechart.pull_apply,hx.flip.jac_col h]
  · rw [electric,electric,hx.pdA_eq h ha,hx.flip.pdA_eq h ha]

end NullPenrose.Characteristic.Goursat.Chart.Stereo
