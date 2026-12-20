module

public import NullPenrose.Restart.PulseCoordinateJet

/-!
# Second-order chain rule for the centered chart
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

/-- A scalar coefficient and its first and second coordinate arrays. -/
structure Component where
  f : Coord → ℝ
  v : ℝ
  d : Coord
  dd : Index → Coord

namespace Component

structure Valid (p : Coord) (F : Component) : Prop where
  smooth : ContDiff ℝ ∞ F.f
  value : F.f p = F.v
  first : ∀ i, pd i F.f p = F.d i
  second : ∀ i j, pd i (pd j F.f) p = F.dd i j

def constant (a : ℝ) : Component where
  f _ := a
  v := a
  d := 0
  dd := 0

def unit (i j : Index) : ℝ := if i = j then 1 else 0

def coordinate (k : Index) (a : ℝ) : Component where
  f p := p k
  v := a
  d i := unit k i
  dd := 0

def sum (F G : Component) : Component where
  f p := F.f p + G.f p
  v := F.v + G.v
  d i := F.d i + G.d i
  dd i j := F.dd i j + G.dd i j

def negative (F : Component) : Component where
  f p := -F.f p
  v := -F.v
  d i := -F.d i
  dd i j := -F.dd i j

def difference (F G : Component) : Component := F.sum G.negative

def product (F G : Component) : Component where
  f p := F.f p * G.f p
  v := F.v * G.v
  d i := F.d i * G.v + F.v * G.d i
  dd i j := F.dd i j * G.v + F.d j * G.d i + (F.d i * G.d j + F.v * G.dd i j)

def reciprocal (F : Component) : Component where
  f p := (F.f p)⁻¹
  v := F.v⁻¹
  d i := -F.d i / F.v^2
  dd i j := (-F.dd i j * F.v^2 - (-F.d j)*(2*F.v*F.d i)) / (F.v^2)^2

instance : Add Component := ⟨sum⟩
instance : _root_.Sub Component := ⟨difference⟩
instance : Neg Component := ⟨negative⟩
instance : Mul Component := ⟨product⟩
instance : Inv Component := ⟨reciprocal⟩
instance (n : ℕ) : OfNat Component n := ⟨constant n⟩

theorem valid_const (p : Coord) (a : ℝ) : (constant a).Valid p := by
  refine ⟨contDiff_const,rfl,fun _ => deriv_const _ _,?_⟩
  intro i j
  simp [pd,constant]

theorem pd_coordinate (p : Coord) (i k : Index) :
    pd i (fun z => z k) p = unit k i := by
  have h := (hasDerivAt_pi.mp (hasDerivAt_update p i (p i)) k).deriv
  simpa only [pd,Pi.single_apply,unit] using h

theorem valid_coordinate (p : Coord) (k : Index) {a : ℝ} (ha : p k = a) :
    (coordinate k a).Valid p := by
  refine ⟨by unfold coordinate; dsimp; fun_prop,ha,fun i => pd_coordinate _ i k,?_⟩
  intro i j
  change pd i (pd j (fun z => z k)) p = 0
  rw [show pd j (fun z => z k) = fun _ => unit k j from funext fun y => pd_coordinate y j k]
  exact deriv_const _ _


namespace Valid

variable {p : Coord} {F G : Component} (hF : F.Valid p) (hG : G.Valid p)
include hF

theorem d (i : Index) :
    HasDerivAt (fun t => F.f (update p i t)) (F.d i) (p i) :=
  (pd_spec hF.smooth p i).congr_deriv (hF.first i)

theorem dd (i j : Index) :
    HasDerivAt (fun t => pd j F.f (update p i t)) (F.dd i j) (p i) :=
  (pd_spec (pd_smooth hF.smooth j) p i).congr_deriv (hF.second i j)

theorem neg : (-F).Valid p := by
  have hd (j : Index) : pd j (-F).f = fun z => -pd j F.f z :=
    funext fun z => (pd_spec hF.smooth z j).neg.deriv
  refine ⟨hF.smooth.neg,congrArg Neg.neg hF.value,?_,?_⟩
  · intro i
    simp only [hd,hF.first]
    rfl
  · intro i j
    rw [hd]
    exact (hF.dd i j).neg.deriv

theorem inv (hn : ∀ z, F.f z ≠ 0) : (F⁻¹).Valid p := by
  have hd (j : Index) : pd j (F⁻¹).f = fun z => -pd j F.f z / F.f z ^ 2 := by
    funext z
    have h := (pd_spec hF.smooth z j).inv (by rw [update_eq_self]; exact hn _)
    simpa only [update_eq_self,pd] using! h.deriv
  refine ⟨hF.smooth.inv hn,congrArg Inv.inv hF.value,?_,?_⟩
  · intro i
    simp only [hd,hF.first,hF.value]
    rfl
  · intro i j
    rw [hd]
    have h := (hF.dd i j).neg.fun_div ((hF.d i).fun_pow 2)
      (by rw [update_eq_self]; exact pow_ne_zero _ (hn _))
    simpa only [update_eq_self,hF.first,hF.value,Nat.cast_ofNat,Nat.reduceSub,pow_one,
      Pi.neg_apply] using! h.deriv

include hG

theorem add : (F + G).Valid p := by
  have hd (j : Index) : pd j (F + G).f = fun z => pd j F.f z + pd j G.f z :=
    funext fun z => ((pd_spec hF.smooth z j).fun_add (pd_spec hG.smooth z j)).deriv
  refine ⟨hF.smooth.add hG.smooth,congrArg₂ (· + ·) hF.value hG.value,?_,?_⟩
  · intro i
    simp only [hd,hF.first,hG.first]
    rfl
  · intro i j
    rw [hd]
    exact ((hF.dd i j).fun_add (hG.dd i j)).deriv

theorem sub : (F - G).Valid p := hF.add hG.neg

theorem mul : (F * G).Valid p := by
  have hd (j : Index) : pd j (F * G).f =
      fun z => pd j F.f z * G.f z + F.f z * pd j G.f z := by
    funext z
    have h := (pd_spec hF.smooth z j).fun_mul (pd_spec hG.smooth z j)
    simpa only [update_eq_self] using! h.deriv
  refine ⟨hF.smooth.mul hG.smooth,congrArg₂ (· * ·) hF.value hG.value,?_,?_⟩
  · intro i
    simp only [hd,hF.first,hG.first,hF.value,hG.value]
    rfl
  · intro i j
    rw [hd]
    have h := ((hF.dd i j).fun_mul (hG.d i)).fun_add ((hF.d i).fun_mul (hG.dd i j))
    simpa only [update_eq_self,hF.first,hG.first,hF.value,hG.value] using! h.deriv

end Valid


@[simp] theorem const_v (a : ℝ) :
    (constant a).v = a := rfl

@[simp] theorem const_d (a : ℝ) (i : Index) :
    (constant a).d i = 0 := rfl

@[simp] theorem const_dd (a : ℝ) (i j : Index) :
    (constant a).dd i j = 0 := rfl

@[simp] theorem coord_v (k : Index) (a : ℝ) :
    (coordinate k a).v = a := rfl

@[simp] theorem coord_d (k : Index) (a : ℝ) (i : Index) :
    (coordinate k a).d i = unit k i := rfl

@[simp] theorem coord_dd (k : Index) (a : ℝ) (i j : Index) :
    (coordinate k a).dd i j = 0 := rfl

@[simp] theorem add_v (F G : Component) :
    (F + G).v = F.v + G.v := rfl

@[simp] theorem add_d (F G : Component) (i : Index) :
    (F + G).d i = F.d i + G.d i := rfl

@[simp] theorem add_dd (F G : Component) (i j : Index) :
    (F + G).dd i j = F.dd i j + G.dd i j := rfl

@[simp] theorem mul_v (F G : Component) :
    (F * G).v = F.v * G.v := rfl

@[simp] theorem mul_d (F G : Component) (i : Index) :
    (F * G).d i = F.d i * G.v + F.v * G.d i := rfl

@[simp] theorem mul_dd (F G : Component) (i j : Index) :
    (F * G).dd i j = F.dd i j * G.v + F.d j * G.d i + (F.d i * G.d j + F.v * G.dd i j) := rfl

@[simp] theorem sub_v (F G : Component) :
    (F - G).v = F.v - G.v := rfl

@[simp] theorem sub_d (F G : Component) (i : Index) :
    (F - G).d i = F.d i - G.d i := rfl

@[simp] theorem sub_dd (F G : Component) (i j : Index) :
    (F - G).dd i j = F.dd i j - G.dd i j := rfl

@[simp] theorem inv_v (F : Component) :
    (F⁻¹).v = F.v⁻¹ := rfl

@[simp] theorem inv_d (F : Component) (i : Index) :
    (F⁻¹).d i = -F.d i / F.v^2 := rfl

@[simp] theorem inv_dd (F : Component) (i j : Index) :
    (F⁻¹).dd i j = (-F.dd i j * F.v^2 - (-F.d j)*(2*F.v*F.d i)) / (F.v^2)^2 := rfl

@[simp] theorem neg_v (F : Component) :
    (-F).v = -F.v := rfl

@[simp] theorem neg_d (F : Component) (i : Index) :
    (-F).d i = -F.d i := rfl

@[simp] theorem neg_dd (F : Component) (i j : Index) :
    (-F).dd i j = -F.dd i j := rfl

@[simp] theorem nat_v (n : ℕ) :
    (OfNat.ofNat n : Component).v = n := rfl

@[simp] theorem nat_d (n : ℕ) (i : Index) :
    (OfNat.ofNat n : Component).d i = 0 := rfl

@[simp] theorem nat_dd (n : ℕ) (i j : Index) :
    (OfNat.ofNat n : Component).dd i j = 0 := rfl


end Component

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
