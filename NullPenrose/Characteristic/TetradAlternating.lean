module

public import NullPenrose.Characteristic.TetradVolume

/-!
# Alternation and linearity of metric volume
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Tetrad

variable (T : Tetrad) (M : Raw) (y a b c d : Event)

lemma rows_leg (i : Fin 4) : T.rows M y a b c d i = T.coords M y (![a,b,c,d] i) := by
  fin_cases i <;> rfl

lemma volume_swap {w x u v : Event} {i j : Fin 4} (hne : i ≠ j)
    (hp : ∀ k, ![a,b,c,d] k = ![w,x,u,v] ((Equiv.swap i j) k)) :
    T.vol M y a b c d = -T.vol M y w x u v := by
  have he : T.rows M y a b c d = (T.rows M y w x u v).submatrix (Equiv.swap i j) id := by
    ext k l
    rw [Matrix.submatrix_apply,rows_leg,rows_leg,hp k]
    rfl
  rw [vol,vol,he,Matrix.det_permute,Equiv.Perm.sign_swap hne]
  simp

lemma swap12 : T.vol M y a b c d = -T.vol M y b a c d :=
  T.volume_swap M y a b c d (i := 0) (j := 1) (by decide)
    (fun k => by fin_cases k <;> rfl)

lemma dup12 : T.vol M y a a c d = 0 :=
  eq_zero_of_neg_eq (T.swap12 M y a a c d).symm

lemma swap13 : T.vol M y a b c d = -T.vol M y c b a d :=
  T.volume_swap M y a b c d (i := 0) (j := 2) (by decide)
    (fun k => by fin_cases k <;> rfl)

lemma dup13 : T.vol M y a b a d = 0 :=
  eq_zero_of_neg_eq (T.swap13 M y a b a d).symm

lemma swap14 : T.vol M y a b c d = -T.vol M y d b c a :=
  T.volume_swap M y a b c d (i := 0) (j := 3) (by decide)
    (fun k => by fin_cases k <;> rfl)

lemma dup14 : T.vol M y a b c a = 0 :=
  eq_zero_of_neg_eq (T.swap14 M y a b c a).symm

lemma swap23 : T.vol M y a b c d = -T.vol M y a c b d :=
  T.volume_swap M y a b c d (i := 1) (j := 2) (by decide)
    (fun k => by fin_cases k <;> rfl)

lemma dup23 : T.vol M y a b b d = 0 :=
  eq_zero_of_neg_eq (T.swap23 M y a b b d).symm

lemma swap24 : T.vol M y a b c d = -T.vol M y a d c b :=
  T.volume_swap M y a b c d (i := 1) (j := 3) (by decide)
    (fun k => by fin_cases k <;> rfl)

lemma dup24 : T.vol M y a b c b = 0 :=
  eq_zero_of_neg_eq (T.swap24 M y a b c b).symm

lemma swap34 : T.vol M y a b c d = -T.vol M y a b d c :=
  T.volume_swap M y a b c d (i := 2) (j := 3) (by decide)
    (fun k => by fin_cases k <;> rfl)

lemma dup34 : T.vol M y a b c c = 0 :=
  eq_zero_of_neg_eq (T.swap34 M y a b c c).symm

lemma rows_update (e : Event) :
    (T.rows M y a b c d).updateRow 3 (T.coords M y e) = T.rows M y a b c e := by
  ext i j
  fin_cases i <;> rfl

lemma vol_last : IsLinearMap ℝ (T.vol M y a b c) := by
  let R := T.rows M y a b c 0
  constructor
  · intro u v
    have he := Matrix.det_updateRow_add R 3 (T.coords M y u) (T.coords M y v)
    rw [← coords_add] at he
    simp only [R,rows_update] at he
    exact he
  · intro r u
    have he := Matrix.det_updateRow_smul R 3 r (T.coords M y u)
    rw [← coords_smul] at he
    simp only [R,rows_update] at he
    exact he

lemma vol_before : IsLinearMap ℝ (fun c => T.vol M y a b c d) := by
  have h := T.vol_last M y a b d
  constructor
  · intro u v
    rw [swap34,swap34 _ _ _ _ _ u,swap34 _ _ _ _ _ v,h.map_add]
    ring
  · intro r u
    rw [swap34,swap34 _ _ _ _ _ u,h.map_smul,smul_neg]

end Tetrad

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
