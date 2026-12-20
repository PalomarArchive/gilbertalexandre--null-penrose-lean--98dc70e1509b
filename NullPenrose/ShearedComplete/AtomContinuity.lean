module

public import NullPenrose.ShearedComplete.AtomLocal

/-!
# Continuity of the optical fields in angular and affine variables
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


namespace Atom


abbrev Param := Angle × ℝ

def point (z : Param) := (z.2,sky z.1)

lemma point_c : Continuous point := continuous_snd.prodMk (D2.sky_c.comp continuous_fst)
lemma point_mem (z : Param) : (point z).2 ∈ S2 := nVec_dot_self _ _

lemma sky_matrix {E : Base → Endo} (hE : Continuous E) (i j) :
    Continuous (fun z : Param => skyBlock E z.1 z.2 i j) :=
  ((hE.comp point_c).clm_apply ((D2.axes_c j).comp continuous_fst)).dotProduct
    ((D2.axes_c i).comp continuous_fst)

lemma sky_project {W : Base → V3} (hW : Continuous W) (i) :
    Continuous (fun z : Param => project (axes z.1) (W (point z)) i) :=
  (hW.comp point_c).dotProduct ((D2.axes_c i).comp continuous_fst)

lemma sky_angular {E : Base → Endo} (hE : ContDiff ℝ 1 E) (i j k) :
    Continuous (fun z : Param => angularJet E z.1 z.2 i j k) := by
  simp_rw [Angular.angular_deriv_eq hE]
  have hc := ((Angular.smooth hE).continuous_fderiv one_ne_zero).comp point_c
  exact ((hc.clm_apply (continuous_const.prodMk ((D2.axes_c i).comp continuous_fst))).clm_apply
    ((D2.axes_c k).comp continuous_fst)).dotProduct ((D2.axes_c j).comp continuous_fst)

lemma sky_L {E : Base → Endo} (hE : ContDiff ℝ 1 E) (i) :
    Continuous (fun z : Param => L (angularJet E z.1 z.2) i) := by
  fin_cases i
  · exact (sky_angular hE 0 1 1).sub (sky_angular hE 1 1 0)
  exact (sky_angular hE 1 0 0).sub (sky_angular hE 0 0 1)

lemma P_scalar {M : Param → M2} {w : Param → Plane}
    (hm : ∀ i j, Continuous (fun z => M z i j)) (hw : ∀ i, Continuous (fun z => w z i)) (i) :
    Continuous (fun z => P (M z) (w z) i) := by
  fin_cases i
  · exact ((hm 1 1).mul (hw 0)).sub ((hm 1 0).mul (hw 1))
  exact ((hm 0 0).mul (hw 1)).sub ((hm 0 1).mul (hw 0))


namespace Piece

variable (R : D2.Piece)

lemma M_c (i j) : Continuous (fun z : Param => R.M z.1 z.2 i j) :=
  sky_matrix R.frame.continuous i j

lemma V_c (i j) : Continuous (fun z : Param => R.V z.1 z.2 i j) :=
  sky_matrix (radial_smooth (k := 2) R.frame).continuous i j

lemma N_c (i j) : Continuous (fun z : Param => R.N z.1 z.2 i j) :=
  sky_matrix (radial_C1 (radial_smooth (k := 2) R.frame)).continuous i j

lemma det_c : Continuous (fun z : Param => (R.M z.1 z.2).det) := by
  simp only [Matrix.det_fin_two]
  exact ((M_c R _ _).mul (M_c R _ _)).sub ((M_c R _ _).mul (M_c R _ _))

lemma mixed_c {W : Param → M2} (hw : ∀ i j, Continuous (fun p => W p i j)) {z : Param} (hd : 0 < (R.M z.1 z.2).det) (i j) :
    ContinuousAt (fun p : Param => (W p * inverse (R.M p.1 p.2)) i j) z := by
  have hh (k) : Continuous (fun p : Param => adj (R.M p.1 p.2) k j) := by
    have hm := M_c R
    fin_cases k <;> fin_cases j <;> simp only [adj,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,Fin.zero_eta,Fin.mk_one] <;> fun_prop
  have he (p : Param) : (W p * inverse (R.M p.1 p.2)) i j =
      (R.M p.1 p.2).det⁻¹ * (∑ k, W p i k * adj (R.M p.1 p.2) k j) := by
    rw [inverse,Matrix.mul_smul,← Matrix.mul_apply]
    rfl
  simp only [he]
  exact ((det_c R).continuousAt.inv₀ hd.ne').mul
    (continuous_finsetSum _ fun k _ => (hw i k).mul (hh k)).continuousAt


lemma A_c {z : Param} (hd : 0 < (R.M z.1 z.2).det) (i j) :
    ContinuousAt (fun p : Param => R.A p.1 p.2 i j) z :=
  mixed_c R (V_c R) hd i j

lemma j_c {z : Param} (hd : 0 < (R.M z.1 z.2).det) :
    ContinuousAt (fun p : Param => R.j p.1 p.2) z := by
  have h := mixed_c R (N_c R) hd
  simp only [D2.Piece.j,focusing,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
  exact ((h 0 0).add (h 1 1)).neg.div_const _

lemma current_c {z : Param} (hd : 0 < (R.M z.1 z.2).det) :
    ContinuousAt (fun p : Param =>
      sq (displacement (R.M p.1 p.2) (R.J p.1 p.2))) z := by
  have h (i) : Continuous (fun p : Param => P (R.M p.1 p.2) (R.J p.1 p.2) i) :=
    P_scalar (M_c R) (sky_project R.current) i
  have hv : ContinuousAt (fun p : Param => 1 / (R.M p.1 p.2).det) z :=
    continuousAt_const.div (det_c R).continuousAt hd.ne'
  exact ((hv.mul (h 0).continuousAt).pow 2).add ((hv.mul (h 1).continuousAt).pow 2)

end Piece

end Atom

end RN


end

end NullPenrose.ShearedFit
