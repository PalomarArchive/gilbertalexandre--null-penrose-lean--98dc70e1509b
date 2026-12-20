module

public import NullPenrose.Restart.CornerEinsteinData

/-!
# Exact reduction of Einstein–Maxwell to the characteristic wave theorem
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

namespace Einstein

open scoped Matrix.Norms.Operator

def domain : Set (Slice × Value) := {s | IsUnit (metricL s.2)}

theorem domain_open : IsOpen domain := by
  have h : Continuous (fun z : Slice × Value => metricL z.2) :=
    metricL.continuous.comp continuous_snd
  simp only [domain,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact isOpen_ne_fun h.matrix_det continuous_const

def component (i j : Index) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => g i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def symbol (s : Slice × Value) : Symbol := fun i j => (metricL s.2)⁻¹ i j

theorem symbol_smooth (s : Slice × Value) (h : s ∈ domain) :
    ContDiffAt ℝ ∞ symbol s := by
  have hg : ContDiffAt ℝ ∞ (fun z : Slice × Value => metricL z.2) s := by fun_prop
  have hi : ContDiffAt ℝ ∞ Ring.inverse (metricL s.2) :=
    contDiffAt_ringInverse ℝ (show IsUnit (metricL s.2) from h).unit
  have ht : ContDiffAt ℝ ∞ (fun z : Slice × Value => (metricL z.2)⁻¹) s := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact hi.comp s hg
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (component i j).contDiff.contDiffAt.comp s ht

variable (B : GaugeData) (ν : ℝ)

def rhsMetric (s : Argument) : Mat :=
  B.rhsG ν (toChart s.1) (metricL s.2.1) (metricL s.2.1)⁻¹
    (potentialL s.2.1) (dg s.2.2) (da s.2.2)

def rhsPotential (s : Argument) : Coord :=
  B.rhsA (toChart s.1) (metricL s.2.1) (metricL s.2.1)⁻¹
    (potentialL s.2.1) (dg s.2.2) (da s.2.2)

theorem rhs_symm (s : Argument) : (rhsMetric B ν s).IsSymm := by
  ext i j
  exact B.rhsG_symm ν _ _ _ (metric_symm _) (inverse_symm _) (fun _ => metric_symm _) j i

def source (s : Argument) : Value := pair (rhsMetric B ν s) (rhs_symm B ν s) (rhsPotential B s)

theorem source_smooth (s : Argument) (h : (s.1,s.2.1) ∈ domain) :
    ContDiffAt ℝ ∞ (source B ν) s := by
  have hj := jet_smooth s h
  have hg : ContDiffAt ℝ ∞ (fun z => (source B ν z).1) s := by
    refine contDiffAt_pi.mpr fun z => ?_
    induction z using Sym2.ind with
    | _ i j =>
      have hk := (B.rhsG_smooth ν i j).contDiffAt.comp s hj
      simp only [Function.comp_def,jet] at hk
      change ContDiffAt ℝ ∞ (fun z => rhsMetric B ν z i j) s
      exact hk
  have ha : ContDiffAt ℝ ∞ (rhsPotential B) s := by
    refine contDiffAt_pi.mpr fun i => ?_
    have hk := (B.rhsA_smooth i).contDiffAt.comp s hj
    simp only [Function.comp_def,jet] at hk
    exact hk
  exact hg.prodMk ha

def formula : Formula Value where
  domain := domain
  isOpen := domain_open
  metric := symbol
  source := source B ν
  smooth := symbol_smooth
  smoothSource := source_smooth B ν
  symmetric s _ i j := (inverse_symm s.2).apply j i

variable {u : Slice → Value}

theorem symbol_eq (u : Slice → Value) (p : Slice) :
    (fun i j => Gauge.inv (metric u) (toChart p) i j) = symbol (p,u p) := by
  simp only [Gauge.inv,metric,from_to]
  rfl

theorem source_eq_at {p : Slice} (hu : ContDiffAt ℝ ∞ u p) :
    metricL (source B ν (p,u p,first u p)) = B.rhsG ν (toChart p) (metric u (toChart p))
      (metric u (toChart p))⁻¹ (potential u (toChart p))
      (pdM (metric u) (toChart p)) (pdA (potential u) (toChart p)) ∧
    potentialL (source B ν (p,u p,first u p)) = B.rhsA (toChart p) (metric u (toChart p))
      (metric u (toChart p))⁻¹ (potential u (toChart p))
      (pdM (metric u) (toChart p)) (pdA (potential u) (toChart p)) := by
  rw [metric_first_at hu,potential_first_at hu]
  simp only [source,metric_pair,potential_pair,metric,potential,from_to]
  exact ⟨rfl,rfl⟩

theorem source_eq (hu : ContDiff ℝ ∞ u) (p : Slice) :
    metricL (source B ν (p,u p,first u p)) = B.rhsG ν (toChart p) (metric u (toChart p))
      (metric u (toChart p))⁻¹ (potential u (toChart p))
      (pdM (metric u) (toChart p)) (pdA (potential u) (toChart p)) ∧
    potentialL (source B ν (p,u p,first u p)) = B.rhsA (toChart p) (metric u (toChart p))
      (metric u (toChart p))⁻¹ (potential u (toChart p))
      (pdM (metric u) (toChart p)) (pdA (potential u) (toChart p)) :=
  source_eq_at B ν hu.contDiffAt

theorem system_iff_at {p : Slice} (hu : ContDiffAt ℝ ∞ u p) (hs : IsUnit (metric u (toChart p))) :
    ReducedAt (metric u) (exterior (potential u)) ν
      (B.C (metric u)) (B.Υ (metric u) (potential u)) (toChart p) ↔
        (formula B ν).op u p = 0 := by
  have hm : Gauge.Ctwo (metric u) (toChart p) :=
    fun i j => (metric_smooth_at hu i j).of_le (by simp)
  rw [reduced_eq_iff_at B ν hm ((potential_smooth_at hu).of_le (by simp)) hs
      (metric_symm _),Formula.op,sub_eq_zero]
  obtain ⟨hg,ha⟩ := source_eq_at B ν hu
  let x := contract (symbol (p,u p)) (second u p)
  let y := source B ν (p,u p,first u p)
  have h₁ (i j : Index) : (∑ k, ∑ l, (metric u (toChart p))⁻¹ k l *
      RadialChart.pd k (RadialChart.pd l (fun z => metric u z i j)) (toChart p)) =
      entry i j x := by
    have h := component_wave_at hu (entry i j) (metric u)
    rw [symbol_eq] at h
    exact h
  have h₂ (i : Index) : (∑ k, ∑ l, (metric u (toChart p))⁻¹ k l *
      RadialChart.pd k (RadialChart.pd l (fun z => potential u z i)) (toChart p)) =
      oneForm i x := by
    have h := component_wave_at hu (oneForm i) (metric u)
    rw [symbol_eq] at h
    exact h
  constructor
  · rintro ⟨h,k⟩
    change x = y
    apply value_ext
    · intro i j
      rw [← h₁,h]
      exact (congrFun (congrFun hg i) j).symm
    intro i
    rw [← h₂,k]
    exact (congrFun ha i).symm
  intro he
  change x = y at he
  constructor
  · intro i j
    rw [h₁,he]
    exact congrFun (congrFun hg i) j
  intro i
  rw [h₂,he]
  exact congrFun ha i

theorem system_iff (hu : ContDiff ℝ ∞ u) (p : Slice) (hs : IsUnit (metric u (toChart p))) :
    ReducedAt (metric u) (exterior (potential u)) ν
      (B.C (metric u)) (B.Υ (metric u) (potential u)) (toChart p) ↔
        (formula B ν).op u p = 0 :=
  system_iff_at B ν hu.contDiffAt hs

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
