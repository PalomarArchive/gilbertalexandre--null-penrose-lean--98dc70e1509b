module

public import NullPenrose.Restart.CornerEinsteinData
public import NullPenrose.Restart.CornerLegTransport
public import NullPenrose.Characteristic.ReducedAxis

/-!
# Successive affine transport of the positive boost weights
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

namespace Hierarchy

open GaugeData (axisWeight LinearAlong SourceWeight)
open Leg (Parameters generator)

variable {u v i j : Index} {k : ℤ} {x y : Value}

def weightG (u v i j : Index) := axisWeight u v i + axisWeight u v j + 1

def weightA (u v i : Index) := axisWeight u v i + 1

def weight (u v : Index) : Sym2 Index → ℤ :=
  Sym2.lift ⟨weightG u v,fun i j => by unfold weightG;omega⟩

def project (u v : Index) (k : ℤ) : Value →L[ℝ] Value :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        (fun z => if weight u v z = k then x.1 z else 0,
         fun i => if weightA u v i = k then x.2 i else 0)
      map_add' := by
        intro x y
        apply Prod.ext
        · funext z
          by_cases he : weight u v z = k <;> simp [he]
        funext i
        by_cases he : weightA u v i = k <;> simp [he]
      map_smul' := by
        intro c x
        apply Prod.ext
        · funext z
          by_cases he : weight u v z = k <;> simp [he]
        funext i
        by_cases he : weightA u v i = k <;> simp [he] }

theorem metric_project (u v : Index) (k : ℤ) (y : Value) (i j : Index) :
    entry i j (project u v k y) = if weightG u v i j = k then entry i j y else 0 := rfl

theorem potential_project (u v : Index) (k : ℤ) (y : Value) (i : Index) :
    oneForm i (project u v k y) = if weightA u v i = k then oneForm i y else 0 := rfl

structure Through (u v : Index) (k : ℤ) (x y : Value) : Prop where
  metric : ∀ i j, weightG u v i j ≤ k → entry i j x = entry i j y
  potential : ∀ i, weightA u v i ≤ k → oneForm i x = oneForm i y

theorem axisWeight_hi (u v i : Index) : axisWeight u v i ≤ 1 := by
  unfold axisWeight
  split_ifs <;> norm_num

theorem Through.all (h : Through u v 3 x y) : x = y := by
  apply value_ext
  · exact fun i j => h.metric i j (by
      unfold weightG; linarith [axisWeight_hi u v i,axisWeight_hi u v j])
  exact fun i => h.potential i (by unfold weightA;linarith [axisWeight_hi u v i])

theorem Through.add_project (h : Through u v k x y) (z : Value) (r : ℤ) (hr : k < r) :
    Through u v k (x + project u v r z) y := by
  constructor
  · intro i j hi
    rw [map_add,metric_project,ite_eq_right (hi.trans_lt hr).ne,add_zero,h.metric i j hi]
  intro i hi
  rw [map_add,potential_project,ite_eq_right (hi.trans_lt hr).ne,add_zero,h.potential i hi]

theorem Through.step {r : ℤ} (h : Through u v (r-1) x y) (z : Value)
    (hz : project u v r z = project u v r (y - x)) :
    Through u v r (x + project u v r z) y := by
  rw [hz]
  constructor
  · intro i j hi
    rw [map_add,metric_project,map_sub]
    split_ifs with he
    · abel
    rw [add_zero,h.metric i j (by omega)]
  intro i hi
  rw [map_add,potential_project,map_sub]
  split_ifs with he
  · abel
  rw [add_zero,h.potential i (by omega)]

structure Graded (u v : Index) (k : ℤ) (r : ℝ → Value) : Prop where
  metric : ∀ i j, SourceWeight k (axisWeight u v i + axisWeight u v j)
    (fun t => entry i j (r t))
  potential : ∀ i, SourceWeight k (axisWeight u v i) (fun t => oneForm i (r t))

theorem Graded.fixed {r : ℝ → Value} (h : Graded u v k r) (t : ℝ) :
    Through u v (k-1) (r 0) (r t) := by
  constructor
  · intro i j hi
    exact ((h.metric i j).fixed (by unfold weightG at hi;omega) t).symm
  intro i hi
  exact ((h.potential i).fixed (by unfold weightA at hi;omega) t).symm

theorem Graded.linear {r : ℝ → Value} (h : Graded u v k r) (t : ℝ) :
    project u v k (r t) = project u v k (r 0) + t •
      (project u v k (r 1) - project u v k (r 0)) := by
  apply value_ext
  · intro i j
    simp only [map_add,map_sub,map_smul,smul_eq_mul,metric_project]
    split_ifs with he
    · exact (h.metric i j).linear he t
    ring
  intro i
  simp only [map_add,map_sub,map_smul,smul_eq_mul,potential_project]
  split_ifs with he
  · exact (h.potential i).linear he t
  ring

theorem idempotent (u v : Index) (k : ℤ) (x : Value) :
    project u v k (project u v k x) = project u v k x := by
  apply value_ext
  · intro i j
    by_cases h : weightG u v i j = k <;> simp [metric_project,h]
  intro i
  by_cases h : weightA u v i = k <;> simp [potential_project,h]

abbrev Source := Parameters × Value → Value

def Triangular (u v : Index) (R : Source) (z : Parameters) : Prop :=
  ∀ k : ℤ, 1 ≤ k → ∀ y, Through u v 0 y 0 → ∀ w,
    Graded u v k (fun t => R (z,y + t • project u v k w))

def adjust (u v : Index) (k : ℤ) (R : Source) (Y : Parameters → Value) : Source :=
  fun q => project u v k (R (q.1,Y q.1 + project u v k q.2) - generator Y q.1)

variable {R : Source} {z : Parameters} {Y : Parameters → Value}

theorem adjust_affine (h : Triangular u v R z) (hk : 1 ≤ k) (hy : Through u v 0 (Y z) 0) :
    Leg.AffineAt (adjust u v k R Y) z := by
  intro w t
  have hm := (h k hk (Y z) hy w).linear t
  simp only [zero_smul,add_zero,one_smul] at hm
  simp only [adjust,map_smul,map_sub,map_zero,add_zero,hm]
  abel

theorem adjust_smooth (u v : Index) (k : ℤ)
    (h : ∀ y, ContDiffAt ℝ ∞ R (z,y)) (hy : ContDiff ℝ ∞ Y) :
    ContDiffAt ℝ ∞ (adjust u v k R Y) (z,0) := by
  have hd := Leg.generator_smooth hy
  have hA : ContDiff ℝ ∞ (fun q : Parameters × Value =>
      (q.1,Y q.1 + project u v k q.2)) := by fun_prop
  have hh : ContDiffAt ℝ ∞ (fun q : Parameters × Value =>
      R (q.1,Y q.1 + project u v k q.2)) (z,0) :=
    (h (Y z + project u v k 0)).comp (f := fun q : Parameters × Value =>
      (q.1,Y q.1 + project u v k q.2)) (z,0) hA.contDiffAt
  exact (project u v k).contDiff.contDiffAt.comp (z,0)
    (hh.sub (hd.comp contDiff_fst).contDiffAt)

structure Partial (u v : Index) (k : ℤ) (R : Source) (Y : Parameters → Value)
    (K : Set Parameters) : Prop where
  smooth : ContDiff ℝ ∞ Y
  corner : ∀ x, Y (0,x) = 0
  low : ∀ z, Through u v 0 (Y z) 0
  equation : ∀ z ∈ K, Through u v k (generator Y z) (R (z,Y z))

variable {K O : Set Parameters}

theorem Partial.step (h : Partial u v (k-1) R Y K) (hk : 1 ≤ k)
    (hc : IsCompact K) (ho : IsOpen O) (hi : K ⊆ O)
    (hr : ∀ z ∈ O, ∀ y, ContDiffAt ℝ ∞ R (z,y))
    (ht : ∀ z ∈ K, Triangular u v R z) :
    ∃ Z, Partial u v k R Z K := by
  obtain ⟨Z,hz,h₀,he⟩ := Leg.solve hc ho hi
    (fun z hp => adjust_smooth u v k (hr z hp) h.smooth)
    (fun z hp => adjust_affine (ht z hp) hk (h.low z))
  have h₁ := (project u v k).contDiff.comp hz
  refine ⟨Y + project u v k ∘ Z,h.smooth.add h₁,?_,?_,?_⟩
  · intro x
    simp [h.corner,h₀]
  · exact fun z => (h.low z).add_project (Z z) k (by omega)
  intro z hp
  have hf := (ht z hp k hk (Y z) (h.low z) (Z z)).fixed 1
  simp only [zero_smul,one_smul,add_zero] at hf
  have hs := h.equation z hp
  have hh : Through u v (k-1) (generator Y z) (R (z,Y z + project u v k (Z z))) :=
    ⟨fun i j hi => (hs.metric i j hi).trans (hf.metric i j hi),
     fun i hi => (hs.potential i hi).trans (hf.potential i hi)⟩
  rw [Leg.generator_add h.smooth h₁,Leg.generator_linear _ hz,Pi.add_apply,Function.comp_apply]
  apply hh.step
  rw [he z hp,adjust,idempotent]

/-- The negative and zero weights are fixed by the constraints. Each
positive weight solves an affine system along the generators. Three such
steps exhaust the ten symmetric and four electromagnetic components. -/
theorem solve (hc : IsCompact K) (ho : IsOpen O) (hi : K ⊆ O)
    (hr : ∀ z ∈ O, ∀ y, ContDiffAt ℝ ∞ R (z,y))
    (ht : ∀ z ∈ K, Triangular u v R z)
    (hl : ∀ z ∈ K, Through u v 0 0 (R (z,0))) :
    ∃ Y : Parameters → Value, ContDiff ℝ ∞ Y ∧ (∀ x, Y (0,x) = 0) ∧
      (∀ z, Through u v 0 (Y z) 0) ∧ ∀ z ∈ K, generator Y z = R (z,Y z) := by
  have h₀ : Partial u v 0 R (fun _ => 0) K := by
    refine ⟨contDiff_const,fun _ => rfl,fun _ => ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,?_⟩
    intro z hz
    simpa [generator] using hl z hz
  obtain ⟨Y₁,h₁⟩ := Partial.step (k := 1) h₀ (by decide) hc ho hi hr ht
  obtain ⟨Y₂,h₂⟩ := Partial.step (k := 2) h₁ (by decide) hc ho hi hr ht
  obtain ⟨Y₃,h₃⟩ := Partial.step (k := 3) h₂ (by decide) hc ho hi hr ht
  exact ⟨Y₃,h₃.smooth,h₃.corner,h₃.low,fun z hz => (h₃.equation z hz).all⟩

end Hierarchy

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
