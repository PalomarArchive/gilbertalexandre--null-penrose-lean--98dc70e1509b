module

public import NullPenrose.Restart.ShortLegGlobal

/-!
# The radial electrovacuum cylinder with prescribed angular profiles

At the observing cut all angular components of the Maxwell tensor
vanish. The angular gradient in its transverse component at other
radii is taken in the actual chart of the solution.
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
open Stereo.Global

namespace LongLeg.Data

variable (D : Data)

variable {D : Data} {k : Index} {g : Coord → Mat} {a : Coord → Coord}

namespace E1

variable (h : D.E1 i g a p)

include h

theorem electric (hp : p 0 ∈ D.interval) :
    exterior a p 0 1 = D.G i p / (D.r₀ + p 0)^2 := by
  rw [h.field]
  simp [radiation,Companion.Data.Radiation.form,P,D.r_eq hp]

theorem transverse (hk : k ∈ screen 1 0) :
    exterior a p 1 k = (1 / D.r (p 0) - 1 / D.R) * pd k (D.G i) p / 2 := by
  obtain ⟨hk₁,hk₀⟩ := mem_screen.mp hk
  rw [h.field]
  fin_cases k
  · contradiction
  · contradiction
  · rfl
  · rfl

theorem observing (hr : D.r (p 0) = D.R) :
    exterior a p = RadialChart.electricTable (D.G i p / D.R^2) := by
  rw [h.field]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [radiation,Companion.Data.Radiation.form,P,η,hr,RadialChart.electricTable]

end E1

def prescribed (r₀ R ν : ℝ) (h₀ : 0 < r₀) (G M : Direction → ℝ)
    (hG : ∀ x, x ⬝ᵥ x = 1 → ContDiffAt ℝ ∞ G x)
    (hM : ∀ x, x ⬝ᵥ x = 1 → ContDiffAt ℝ ∞ M x) : Data :=
  ⟨r₀,h₀,R,ν,Angular.ofSphere G hG,Angular.ofSphere M hM⟩

/-- Smooth angular profiles prescribe the radial hypersurface for any
strictly ordered positive radii. A single positive width works at all
directions and at both end sections. -/
theorem one_sided {r₀ R r₁ : ℝ} (h₀ : 0 < r₀) (hR : r₀ < R) (h₁ : R < r₁)
    (ν : ℝ) (G M : Direction → ℝ)
    (hG : ∀ x, x ⬝ᵥ x = 1 → ContDiffAt ℝ ∞ G x)
    (hM : ∀ x, x ⬝ᵥ x = 1 → ContDiffAt ℝ ∞ M x) :
    let D := prescribed r₀ R ν h₀ G M hG hM
    ∃ d > 0, ∃ w : Bool → Slice → Value, Coherent w ∧ (∀ i, ContDiff ℝ ∞ (w i)) ∧
      (∀ i, ∀ q : Slice, q.1 ∈ Icc 0 d → q.2.1 ∈ Icc 0 (r₁ - r₀) →
        Stereo.Global.Physical ν (w i) q) ∧
      ∀ x : Direction, x ⬝ᵥ x = 1 → ∀ r ∈ Icc r₀ r₁, ∃ i p,
        RadialChart.chart (Stereo.pole i) p = (r - r₀,0,x) ∧ D.r (p 0) = r ∧
        D.A i p = 1 - M x / r + (G x)^2 / r^2 + ν * r^2 ∧
        D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) p ∧
        (r = R → exterior (Einstein.potential (w i)) p =
          RadialChart.electricTable (G x / R^2)) := by
  intro D
  have hv : 0 < r₁ - r₀ := sub_pos.mpr (hR.trans h₁)
  obtain ⟨d,hd,w,hc,hs,hp,_,he⟩ := D.global_realization hv
  refine ⟨d,hd,w,hc,hs,hp,?_⟩
  intro x hx r hr
  obtain ⟨i,p,hv,hu,ht,_,hi⟩ := angular_cover x hx (r - r₀)
  have hq : p 0 ∈ Icc 0 (r₁ - r₀) := by
    rw [hv]
    exact ⟨sub_nonneg.mpr hr.1,sub_le_sub_right hr.2 _⟩
  have ht' : RadialChart.chart (Stereo.pole i) p = (r - r₀,0,x) :=
    Prod.ext hv (Prod.ext hu ht)
  have hr' : D.r (p 0) = r := by
    rw [D.r_eq (D.interval_contains _ hq),hv]
    change r₀ + (r - r₀) = r
    ring
  have hg : D.G i p = G x := congrArg G ht
  have hm : D.M i p = M x := congrArg M ht
  have e := he i _ ⟨hu,hq,hi⟩
  refine ⟨i,p,ht',hr',?_,e,fun h => ?_⟩
  · rw [A,hr',hg,hm]
    rfl
  rw [e.observing (hr'.trans h),hg]
  rfl

end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
