module

public import NullPenrose.Characteristic.LegStress
public import NullPenrose.Restart.CompanionGauss
public import NullPenrose.Restart.ExtensionMomentumFrame

/-!
# Transverse correction of the electric scalar

A linear correction in the defining coordinate changes the electric
scalar while preserving the tangential potential, its radiation, and
the focusing equation.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg

namespace ExtensionGauss

variable {a b : Coord → Coord} {φ ψ : Coord → ℝ} {p : Coord}
  {g : Coord → Mat} {Ω : Set Coord} {ν : ℝ}

/-- A transverse linear correction to the generator slot of the
potential. The electric scalar increases by φ on the null face. -/
def repair (a : Coord → Coord) (φ : Coord → ℝ) (z : Coord) : Coord :=
  fun k => a z k - if k = 1 then z 0 * φ z else 0

theorem smooth (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (repair a φ) := by
  refine contDiff_pi.mpr fun k => (contDiff_pi.mp ha k).sub ?_
  by_cases hk : k = 1
  · simp only [hk,ite_true]
    exact (show ContDiff ℝ ∞ (fun z : Coord => z 0) by fun_prop).mul hφ
  simp only [ite_eq_right hk]
  exact contDiff_const

theorem same (a : Coord → Coord) (φ : Coord → ℝ) (hp : p 0 = 0) :
    repair a φ p = a p := by
  ext k
  simp [repair,hp]

theorem derivative (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) (hp : p 0 = 0)
    (i j : Index) :
    pdA (repair a φ) p i j = pdA a p i j - if i = 0 ∧ j = 1 then φ p else 0 := by
  by_cases hj : j = 1
  · subst j
    simp only [pdA,Matrix.of_apply,repair,ite_true,and_true]
    rw [Companion.partial_sub (contDiff_pi.mp ha 1)
      ((show ContDiff ℝ ∞ (fun z : Coord => z 0) by fun_prop).mul hφ),
      Fields.pd_product (by fun_prop) hφ,Component.pd_coordinate,hp]
    simp [Component.unit,eq_comm]
  simp [pdA,repair,hj]

theorem electric_eq (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) (hp : p 0 = 0) :
    electric 0 1 (pdA (repair a φ) p) = electric 0 1 (pdA a p) + φ p := by
  simp [electric,derivative ha hφ hp]
  ring

theorem field (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) (hp : p 0 = 0)
    (i j : Index) :
    exterior (repair a φ) p i j = exterior a p i j -
      (if i = 0 ∧ j = 1 then φ p else 0) +
      (if j = 0 ∧ i = 1 then φ p else 0) := by
  change pdA (repair a φ) p i j - pdA (repair a φ) p j i =
    pdA a p i j - pdA a p j i - _ + _
  rw [derivative ha hφ hp,derivative ha hφ hp]
  ring

theorem vanishes (a : Coord → Coord) (hφ : φ p = 0) : repair a φ p = a p := by
  ext k
  simp [repair,hφ]

theorem generator_stress (L : NullBlock 0 1 (g p)) (a : Coord → Coord) :
    stress (g p) (exterior a p) 1 1 =
      2 * angularTrace 0 1 (g p) (fun i j => exterior a p 1 i * exterior a p 1 j) := by
  have hv : exterior a p 1 1 = 0 := sub_self _
  simp only [stress,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,field_pair L,L.generator,
    hv,show (1:Index) ≠ 0 by decide,ite_false,mul_zero,zero_mul,neg_zero,sub_zero,
    zero_add]

open ExtensionMomentum

theorem focus (F : Frame g Ω) (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (hp : p ∈ Ω) (ν : ℝ) :
    EinsteinResidual g (repair a φ) ν p 1 1 = EinsteinResidual g a ν p 1 1 := by
  rw [EinsteinResidual,EinsteinResidual,generator_stress (F.block p hp),
    generator_stress (F.block p hp)]
  congr 2
  apply trace_congr
  intro i hi j hj
  simp [field ha hφ (F.axis p hp),(mem_screen.mp hi).1,(mem_screen.mp hj).1]

lemma smooth_field (ha : ContDiff ℝ ∞ a) (i j : Index) :
    ContDiff ℝ ∞ (fun z => exterior a z i j) :=
  (pd_smooth (contDiff_pi.mp ha j) i).sub (pd_smooth (contDiff_pi.mp ha i) j)

lemma derivative_field (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (hp : p 0 = 0) {i : Index} (hi : i ≠ 0) (j : Index) :
    pd i (fun z => exterior (repair a φ) z j 1) p =
      pd i (fun z => exterior a z j 1) p - if j = 0 then pd i φ p else 0 := by
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_left rfl,← Companion.partial_sub (smooth_field ha 0 1) hφ]
    exact (through_plane 0 hp).partial hi (smooth_field (smooth ha hφ) 0 1)
      ((smooth_field ha 0 1).sub hφ) (fun _ hz => by simp [field ha hφ hz]) hp
  rw [ite_eq_right hj,sub_zero]
  exact (through_plane 0 hp).partial hi (smooth_field (smooth ha hφ) j 1)
    (smooth_field ha j 1) (fun _ hz => by simp [field ha hφ hz,hj]) hp

end ExtensionGauss

end NullPenrose.ShearedFit.RN.Pulse.Development
