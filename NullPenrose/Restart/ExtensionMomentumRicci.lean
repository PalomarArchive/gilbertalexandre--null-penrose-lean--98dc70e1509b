module

public import NullPenrose.Restart.ExtensionMomentumAlgebra
public import NullPenrose.Restart.ExtensionMomentumFrame

/-!
# Generator and momentum Ricci components in affine gauge
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData (gamma Directional)
open GaugeData.Leg

namespace ExtensionMomentum

open ExtensionFocus

/-- All terms common to any two affine jets with the same intrinsic data. -/
def intrinsic (g : Coord → Mat) (p : Coord) (i : Index) :=
  (∑ k ∈ screen 0 1, pd k (fun z => christoffel g z k 1 i) p) -
    RadialChart.gradient (christoffel g) p 1 i +
  (∑ k ∈ screen 0 1, christoffel g p k 1 i * RadialChart.contraction (christoffel g p) k) -
  ∑ k ∈ screen 0 1, ∑ l ∈ screen 0 1, christoffel g p k i l * christoffel g p l 1 k

variable {g : Coord → Mat} {p : Coord} {Ω : Set Coord} {i : Index}

namespace Frame

variable (F : Frame g Ω) (hp : p ∈ Ω)
include F hp

lemma transverse (hi : i ≠ 0) :
    pd 0 (fun z => christoffel g z 0 1 i) p =
      ∑ k, pdM g p 0 1 k * christoffel g p k 1 i := by
  have hd := (F.through p hp).constant hi
    (Directional.of_smooth (pdM_smooth F.smooth 0 1 1) i) F.affine hp
  rw [normal_derivative F.smooth (F.block p hp), mixed_eq F.smooth, hd, add_zero,
    add_sub_cancel_right]
  rfl

lemma along (hi : i ≠ 0) :
    pd 1 (fun z => christoffel g z 1 1 i) p =
      pd 1 (fun z => pdM g z 0 1 i) p / 2 := by
  have hd := gamma_directional F.smooth (F.block p hp).unit 1 1 1 i
  have he := (Directional.of_smooth (p := p) (pdM_smooth F.smooth 0 1 i) 1).div_const 2
  exact hd.pd_eq.trans ((F.through p hp).equal (by decide : (1:Index) ≠ 0) hd he
    (fun _ hz => gamma_v (F.jet hz) hi) hp)

lemma contraction_sum (hi : i ≠ 0) :
    (∑ k, christoffel g p k 1 i * RadialChart.contraction (christoffel g p) k) =
      pdM g p 0 1 i / 2 * theta g p +
        ∑ k ∈ screen 0 1, christoffel g p k 1 i * RadialChart.contraction (christoffel g p) k := by
  have h := F.jet hp
  have he : christoffel g p = gamma (g p)⁻¹ (pdM g p) := rfl
  rw [split h.distinct, he, normal_affine h (F.affine p hp), zero_mul, zero_add,
    gamma_v h hi, h.ctrace_v]
  rfl

theorem ricci_generator (hi : i ≠ 0) :
    ricci g p 1 i = intrinsic g p i +
      (pd 1 (fun z => pdM g z 0 1 i) p + theta g p * pdM g p 0 1 i) / 2 := by
  have h := F.jet hp
  have he : christoffel g p = gamma (g p)⁻¹ (pdM g p) := rfl
  rw [ricci, Matrix.add_apply, Matrix.sub_apply, RadialChart.divergence, Matrix.of_apply,
    split h.distinct, F.transverse hp hi, F.along hp hi, quadratic,
    Matrix.of_apply, Finset.sum_sub_distrib, F.contraction_sum hp hi, intrinsic, he,
    mixed_pair h (F.affine p hp) hi]
  ring

end Frame

end ExtensionMomentum
end NullPenrose.ShearedFit.RN.Pulse.Development
