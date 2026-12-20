module

public import NullPenrose.Restart.CornerStereoAmbient
public import NullPenrose.Restart.CornerStereoTargets

/-!
# Positivity of the inverse angular block

A null block with positive angular metric has a positive inverse screen
form. The inverse is therefore a canonical principal symbol on either
characteristic leg.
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

variable {G : Mat}

theorem Axes.block10 (hx : Axes u v) (h : NullBlock u v G) : NullBlock 1 0 G := by
  rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact ⟨h.distinct.symm,h.unit,h.symm,h.generator,h.transverse⟩

theorem AngularPositive.inverse (hp : AngularPositive G) (h : NullBlock 1 0 G) :
    AngularPositive G⁻¹ := by
  intro x h₀ h₁ hx
  let w := G⁻¹ *ᵥ x
  have he : G *ᵥ w = x := by rw [show w = G⁻¹ *ᵥ x from rfl,Matrix.mulVec_mulVec,h.inverse,one_mulVec]
  have hw : w ≠ 0 := by
    intro e
    apply hx
    rw [← he,e,Matrix.mulVec_zero]
  have hw₀ : w 0 = 0 := by
    change ∑ j, G⁻¹ 0 j * x j = 0
    rw [h.sum_v,h₁,neg_zero]
  have hw₁ : w 1 = 0 := by
    change ∑ j, G⁻¹ 1 j * x j = 0
    rw [h.sum_u,h₀,neg_zero]
  have hh := hp w hw₀ hw₁ hw
  rw [RadialChart.pair,he,dotProduct_comm] at hh
  exact hh

def planeLift (x : Plane) : Spacetime := ![0,0,x 0,x 1]

theorem planeLift_ne {x : Plane} (h : x ≠ 0) : planeLift x ≠ 0 := by
  intro e
  apply h
  ext r
  fin_cases r
  · exact congrFun e 2
  · exact congrFun e 3

theorem planeLift_pair (G : Mat) (x : Plane) :
    RadialChart.pair G (planeLift x) (planeLift x) =
      ∑ i, ∑ j, block (fun r s => G r s) i j * x i * x j := by
  simp [RadialChart.pair,Matrix.mulVec,dotProduct,block,planeLift,
    Fin.sum_univ_two,Fin.sum_univ_four]
  ring

theorem AngularPositive.canonical (hp : AngularPositive G) (hx : Axes u v)
    (hG : NullBlock u v G) : Canonical (fun r s => G⁻¹ r s) := by
  have h := hx.block10 hG
  have hs (r s : Index) : G⁻¹ r s = G⁻¹ s r := (h.symm.inv.apply s r)
  refine ⟨hs,?_,?_,?_,?_,?_,?_⟩
  · simp [h.inv_u]
  · simp [h.inv_v]
  · norm_num [cross,h.inv_u,h.inv_v]
  · funext i
    rw [shift,cross,hs i.succ.succ 1]
    fin_cases i <;> simp [h.inv_u]
  · funext i
    rw [shift,cross,hs i.succ.succ 0]
    fin_cases i <;> simp [h.inv_v]
  · intro w hw
    rw [← planeLift_pair]
    exact hp.inverse h _ rfl rfl (planeLift_ne hw)

theorem LegPatch.canonical {O : Set ℝ} {D : Set Plane} {M : MetricFamily}
    {A : PotentialFamily} (L : LegPatch u v O D M A) (hp : p ∈ LegStrip u v O D)
    (ha : AngularPositive (M i p)) :
    Canonical (Einstein.symbol (fromChart p,L.fields i (fromChart p))) := by
  unfold Einstein.symbol
  simp only [LegPatch.fields,Einstein.encodeField,to_from,Einstein.metric_pair]
  exact ha.canonical L.axes (L.block i p hp)

theorem angularPositive_table {r : ℝ} (hr : 0 < r) :
    AngularPositive (RadialChart.metricTable 0 r) := by
  intro x h₀ h₁ hx
  have hh : 0 < x 2 ^ 2 + x 3 ^ 2 := by
    by_contra! ht
    have h₂ : x 2 = 0 := by nlinarith [sq_nonneg (x 3)]
    have h₃ : x 3 = 0 := by nlinarith [sq_nonneg (x 2)]
    apply hx
    ext i
    fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  rw [RadialChart.metric_pair]
  convert mul_pos hr hh using 1
  rw [h₀,h₁]
  ring

theorem canonical_table {r : ℝ} (hr : 0 < r) :
    Canonical (fun i j => (RadialChart.metricTable 0 r)⁻¹ i j) := by
  have hx : Axes 1 0 := Or.inl ⟨rfl,rfl⟩
  have he : BlockRows (RadialChart.metricTable 0 r) := by
    constructor <;> intro s <;> fin_cases s <;> simp [RadialChart.metricTable]
  have hs : (RadialChart.metricTable 0 r).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  exact (angularPositive_table hr).canonical hx (he.nullBlock (angularPositive_table hr) hs hx)

end NullPenrose.Characteristic.Goursat.Chart.Stereo
