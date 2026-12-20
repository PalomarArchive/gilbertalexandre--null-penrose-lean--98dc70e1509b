module

public import NullPenrose.Restart.ExtensionConformal
public import NullPenrose.Restart.ExtensionOneForm
public import NullPenrose.Restart.ExtensionStripSmooth

/-!
# Transport of the momentum correction as an angular one-form
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg
open TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
variable {G H J : MetricFamily} {A T W : PotentialFamily}
variable {p : Coord} {i j : Bool}


open ExtensionMomentum (theta)

def covector (J : Mat) : Coord →L[ℝ] Coord :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y k => if k ∈ screen 0 1 then ∑ a ∈ screen 0 1, J a k * y a else 0
      map_add' := by
        intro x y
        funext k
        by_cases h : k ∈ screen 0 1 <;> simp [h,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c y
        funext k
        by_cases h : k ∈ screen 0 1 <;> simp [h,Finset.mul_sum,mul_left_comm] }

lemma covector_apply (J : Mat) (y : Coord) (k : Index) :
    covector J y k = if k ∈ screen 0 1 then ∑ a ∈ screen 0 1, J a k * y a else 0 := rfl

def forceX (G : MetricFamily) (A : PotentialFamily) (ν : ℝ)
    (i : Bool) (p y : Coord) : Coord :=
  fun k => if k ∈ screen 0 1 then
    -2 * EinsteinResidual (G i) (A i) ν p 1 k - theta (G i) p * y k else 0

namespace Initial
variable (S : Initial ν O D G A)
include S

lemma smooth_X (i : Bool) : Smooth (forceX G A ν i) O D := by
  intro p hp y
  refine contDiffAt_pi.mpr fun k => ?_
  change ContDiffAt ℝ ∞ (fun z : Coord × Coord => forceX G A ν i z.1 z.2 k) (p,y)
  by_cases hk : k ∈ screen 0 1
  · simp only [forceX,ite_eq_left hk]
    have hd : ContDiffAt ℝ ∞ (fun z : Coord × Coord => z.2 k) (p,y) := by fun_prop
    exact (contDiffAt_const.mul ((S.residual_smooth i hp 1 k).comp (p,y) contDiffAt_fst)).sub
      (((S.theta_smooth i hp).comp (p,y) contDiffAt_fst).mul hd)
  simp only [forceX,ite_eq_right hk]
  exact contDiffAt_const

omit S in
lemma flat_X (h₀ : DataEquations 0 1 ν (O ∩ Iic 0) D G A) : StartsFlat O D (forceX G A ν) := by
  intro i p hp
  funext k
  by_cases hk : k ∈ screen 0 1
  · simp [forceX,hk,(h₀ i p hp).1.momentum k hk]
  simp [forceX,hk]

lemma pull_X (hp : p ∈ Stereo.domain i j) (hu : p 0 = 0) (ht : p 1 ∈ O) (y : Coord) :
    forceX G A ν i p (covector (jacMat (Φ i j) p) y) =
      covector (jacMat (Φ i j) p) (forceX G A ν j (Φ i j p) y) := by
  funext k
  by_cases hk : k ∈ screen 0 1
  · simp only [forceX,covector_apply,ite_eq_left hk,S.mixed_change hp hu ht k hk,
      S.theta_same hp hu ht,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ite_eq_left ha]
    ring
  simp [forceX,covector_apply,hk]

theorem initial_momentum :
    ∃ I K X, Window I K ∧ I ⊆ O ∧ K ⊆ D ∧ OneForm I X ∧
      (∀ i, ContDiff ℝ ∞ (X i)) ∧ (∀ i, EqOn (X i) 0 (face K)) ∧
      (DataEquations 0 1 ν (O ∩ Iic 0) D G A → ∀ i, EqOn (X i) 0 (Past I K)) ∧
      ∀ i, ∀ p ∈ strip I K, ∀ k ∈ screen 0 1,
        pd 1 (fun z => X i z k) p + theta (G i) p * X i p k =
          -2 * EinsteinResidual (G i) (A i) ν p 1 k := by
  obtain ⟨I,K,X,w,hc,hi,hk,P⟩ := S.window.paths S.smooth_X
  have h := fun i => (S.smooth_X i).restrict hi hk
  refine ⟨I,K,X,w,hi,hk,?_,P.smooth,P.zero_face,
    fun h₀ => P.vanish h ((flat_X h₀).restrict hi hk) hc w.zero,?_⟩
  · intro i j p hp ht k h₁
    rw [P.compare h w hc hp ht (covector (jacMat (Φ i j) p)) ?_,covector_apply,ite_eq_left h₁]
    intro t h₂ y
    have he := S.pull_X (time_overlap hp t) rfl (hi h₂) y
    rwa [time_natural,time_J hp] at he
  intro i p hp k h₁
  have hd : pd 1 (fun z => X i z k) p = forceX G A ν i p (X i p) k :=
    ((ContinuousLinearMap.proj k : Coord →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _
      (P.equation i p hp)).deriv
  rw [hd,forceX,ite_eq_left h₁,sub_add_cancel]

end Initial

namespace Strip
variable (S : Strip ν O D G A)
include S

theorem momentum_solution :
    ∃ I K X, Window I K ∧ I ⊆ O ∧ K ⊆ D ∧ OneForm I X ∧
      (∀ i, ContDiff ℝ ∞ (X i)) ∧ (∀ i, EqOn (X i) 0 (Past I K)) ∧
      ∀ i, ∀ p ∈ strip I K, ∀ k ∈ screen 0 1,
        pd 1 (fun z => X i z k) p + theta (G i) p * X i p k =
          -2 * EinsteinResidual (G i) (A i) ν p 1 k := by
  obtain ⟨I,K,X,w,hi,hk,hx,hs,_,hp,hm⟩ := S.initial.initial_momentum
  exact ⟨I,K,X,w,hi,hk,hx,hs,hp S.past,hm⟩

end Strip

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
