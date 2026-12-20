module

public import NullPenrose.Restart.Lapse
public import NullPenrose.Restart.RadialNull
public import NullPenrose.Restart.RadialMaxwell

/-!
# A four-dimensional realization of the smooth sharpness family
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Matrix Function Filter Topology Set
open scoped ContDiff

namespace RN

namespace Layer

namespace Parameters

open RadialChart

variable (L : Parameters) (Q ν : ℝ)

def profile : RadialChart.Profile where
  r := L.positive
  a := L.lapse Q ν
  pos := L.positive_pos
  smooth_r := L.positive_smooth
  smooth_a := L.lapse_smooth Q ν

def g := (L.profile Q ν).metric

def F := (L.profile Q ν).field Q

def matter (p : RadialChart.Point) :=
  einstein (L.g Q ν) ν p - stress (L.g Q ν p) (L.F Q ν p)

theorem lorentzian (p : RadialChart.Point) :
    ∃ C : Mat, C.det ≠ 0 ∧ Cᵀ * minkowski * C = L.g Q ν p :=
  (L.profile Q ν).signature p

theorem smooth (i j : Index) :
    ContDiff ℝ ∞ (fun p => L.g Q ν p i j) ∧ ContDiff ℝ ∞ (fun p => L.F Q ν p i j) :=
  ⟨(L.profile Q ν).metric_smooth i j,(L.profile Q ν).field_smooth Q i j⟩

theorem maxwell : Closed (L.F Q ν) ∧ Closed (fun p => hodge (L.g Q ν p) (L.F Q ν p)) :=
  (L.profile Q ν).maxwell Q


theorem positive_second {s : ℝ} (hs : 0 ≤ s) : deriv (deriv L.positive) s = L.acceleration s := by
  have ht : 1 / 2 < L.radius s / L.a :=
    (by norm_num : (1:ℝ)/2 < 1).trans_le ((one_le_div L.ha).mpr
      ((le_add_of_nonneg_left hs).trans (cutoff.rδ_bounds L.hδ L.hab hs).1))
  have hg : Continuous (fun t => L.radius t / L.a) := L.radius_smooth.continuous.div_const _
  have he : L.positive =ᶠ[𝓝 s] L.radius := by
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds ht)] with t h
    rw [positive,NullPenrose.Characteristic.Fid_eq (le_of_lt h),mul_div_cancel₀ _ L.ha.ne']
  have h' : deriv L.radius = L.speed := funext fun t => (cutoff.hasDerivAt_rδ t).deriv
  rw [he.deriv.deriv.eq_of_nhds,h',(L.speed_derivative s).deriv]

variable {p : RadialChart.Point}

theorem tidal (hs : 0 ≤ p 0) : (L.profile Q ν).tidal p = 2 * L.density (p 0) := by
  simp only [RadialChart.Profile.tidal,profile,L.positive_second hs,density]
  ring

theorem mixed (hs : 0 ≤ p 0) :
    (L.profile Q ν).mixed ν p =
      L.lapse Q ν (p 0) * L.density (p 0) + (L.coulomb Q (p 0))^2 := by
  have hp := L.positive_pos (p 0)
  have ht := L.transverse_derivative Q ν hs
  rw [RadialChart.Profile.mixed,L.tidal Q ν hs]
  simp only [RadialChart.Profile.angular,profile,(L.positive_derivative hs).deriv,L.positive_second hs,ht,coulomb]
  field_simp
  ring

theorem tangential (hs : L.δ < p 0) :
    (L.profile Q ν).tangential ν p = (L.coulomb Q (p 0))^2 := by
  have ht := L.hδ.le.trans hs.le
  have hp := L.positive_pos (p 0)
  have hh := L.exterior_second Q ν hs
  rw [RadialChart.Profile.tangential,L.tidal Q ν ht,L.density_outer hs.le]
  simp only [RadialChart.Profile.longitudinal,RadialChart.Profile.w,profile,(L.positive_derivative ht).deriv,
    L.speed_outer hs.le,coulomb]
  field_simp at hh ⊢
  linarith only [hh]


/-- The row of the non-electromagnetic stress seen by the generators is
independent of the transverse components of the Einstein equations. -/
theorem matter_row (hs : 0 ≤ p 0) (v : RadialChart.Point) :
    pair (L.matter Q ν p) generator v =
      2 * L.density (p 0) * radialPart (L.lapse Q ν (p 0)) v := by
  rw [matter,g,F,(L.profile Q ν).einstein_eq,(L.profile Q ν).maxwell_stress,
    L.tidal Q ν hs,L.mixed Q ν hs]
  simp only [pair,dotProduct,mulVec,Fin.sum_univ_four,Matrix.sub_apply]
  simp [generator,RadialChart.radialPart,profile,coulomb]
  ring

/-- Directional dominant energy, against every future causal vector of
the actual Lorentzian metric. -/
theorem dominant (hs : 0 ≤ p 0) (v : RadialChart.Point)
    (hv : Future (L.g Q ν p) (L.lapse Q ν (p 0)) v) :
    0 ≤ pair (L.matter Q ν p) generator v := by
  rw [L.matter_row Q ν hs]
  exact mul_nonneg (mul_nonneg zero_le_two (L.density_nonneg hs))
    (future_components ((L.profile Q ν).height_pos p) hv).1

theorem exterior_electrovac (hs : L.δ < p 0) :
    einstein (L.g Q ν) ν p = stress (L.g Q ν p) (L.F Q ν p) := by
  have ht := L.hδ.le.trans hs.le
  rw [g,F,(L.profile Q ν).einstein_eq,(L.profile Q ν).maxwell_stress,
    L.tidal Q ν ht,L.mixed Q ν ht,L.tangential Q ν hs,L.density_outer hs.le]
  simp only [profile,coulomb,zero_mul,zero_add,mul_comm]


theorem radius_eq_sky (hs : 0 ≤ p 0) (i : Index) (hi : i ∈ ({2,3} : Finset Index)) :
    L.g Q ν p i i = (L.radius (p 0))^2 * σ (p 2) (p 3)^2 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;>
    simp [g,RadialChart.Profile.metric,metricTable,RadialChart.Profile.height,
      profile,L.positive_eq hs]

theorem focus_expansion (hs : 0 ≤ p 0) :
    RadialChart.expansion (L.g Q ν) outgoing p = 2 * L.speed (p 0) / L.radius (p 0) := by
  rw [g,(L.profile Q ν).outgoing_expansion]
  simp only [profile,(L.positive_derivative hs).deriv,L.positive_eq hs]

theorem transverse_expansion (hs : 0 ≤ p 0) :
    RadialChart.expansion (L.g Q ν) (L.profile Q ν).inward p =
      -L.total Q ν (p 0) / L.radius (p 0)^2 := by
  rw [g,(L.profile Q ν).inward_expansion,← L.transverse Q ν]
  simp only [profile,(L.positive_derivative hs).deriv,L.positive_eq hs]
  have hp := L.radius_pos hs
  field_simp

theorem marginal (hs : p 0 = 0) :
    RadialChart.expansion (L.g Q ν) (L.profile Q ν).inward p = 0 := by
  rw [L.transverse_expansion Q ν hs.ge,hs,total,intervalIntegral.integral_same,neg_zero,zero_div]

theorem normal_electric (p : RadialChart.Point) :
    pair (L.F Q ν p) generator ((L.profile Q ν).inward p) = L.coulomb Q (p 0) := by
  simp [pair,dotProduct,mulVec,Fin.sum_univ_four,generator,F,RadialChart.Profile.field,
    electricTable,RadialChart.Profile.inward,RadialChart.transverse,profile,coulomb]

theorem field_components (p : RadialChart.Point) (i j : Index) (hi : i ∈ ({2,3} : Finset Index)) :
    L.F Q ν p i j = 0 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> fin_cases j <;>
    simp [F,RadialChart.Profile.field,electricTable]

end Parameters

end Layer

end RN


end

end NullPenrose.ShearedFit
