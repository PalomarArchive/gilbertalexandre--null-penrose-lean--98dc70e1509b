module

public import NullPenrose.ShearedComplete.D2Graph
public import NullPenrose.ShearedComplete.D2Ray

/-!
# The first order flux equation on both sides of the interface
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


namespace D2


namespace Piece

variable (R : Piece) (ω : Angle) {s : ℝ}

lemma flux_cont : Continuous (R.flux ω) := by
  have hd (i j k) : Continuous (fun t => R.D ω t i j k) :=
    Angular.angular_cont (R.frame.of_le (by norm_num)) ω i j k
  have hw (i) : Continuous (fun t => R.v ω t i) :=
    ((R.connection.continuous.comp (continuous_id.prodMk continuous_const)).dotProduct
      continuous_const)
  have hm := R.Mc ω
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp only [flux,Pi.sub_apply,L,P,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,Fin.zero_eta,Fin.mk_one] <;> fun_prop

lemma flux_deriv (h : R.Constraint ω s) (hm : R.MomentumLaw ω s) (i : Fin 2) :
    HasDerivAt (fun t => R.flux ω t i)
      ((R.A ω s *ᵥ (L (R.D ω s) + P (R.M ω s) (R.v ω s))) i -
        P (R.M ω s) (R.J ω s) i) s := by
  have he : R.A ω s * R.M ω s = R.V ω s := by
    rw [A,Matrix.mul_assoc,inverse_left _ h.orientation.ne',Matrix.mul_one]
  have hd : Momentum.mixed (R.M ω s) (R.A ω s) (R.D ω s) (R.DA ω s) = R.H ω s := by
    funext k
    rw [Momentum.mixed,DA,Parallel.opticalJet,Matrix.mul_assoc,inverse_left _ h.orientation.ne',
      Matrix.mul_one,A,sub_add_cancel]
  have hv := hasDerivAt_difference (E := R.M ω) (w := R.v ω) (d := R.D ω)
    (j := R.J ω s) (dA := R.DA ω s) h.orientation.ne' h.parallel
    (by rw [he]; exact R.dM ω s)
    (by rw [hd]; exact fun k => Angular.radial_angular (R.frame.of_le (by norm_num)) ω s k)
    (by rw [← hm]; exact project_deriv R.connection ω s) i
  refine hv.congr_deriv ?_
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

end Piece


namespace Datum

variable (S : Datum)

def complete : Complete where
  u := S.u
  delay := S.delay
  X := S.X
  radius _ := rfl
  W z := (S.atPoint z).W z
  Jm z := (S.atPoint z).Jm z
  e z := (S.atPoint z).e z
  p := S.p
  columns ω s := L ((S.piece ω s).D ω s)

lemma flux_eq (ω : Angle) (s : ℝ) :
    S.complete.γ ω s = (S.piece ω s).flux ω s := by
  rw [Complete.γ,Complete.connection,show S.complete.X = S.X from rfl,S.X_M]
  rfl

lemma flux_cont (ω : Angle) : Continuous (S.complete.γ ω) := by
  change Continuous (fun t => S.complete.γ ω t)
  simp_rw [S.flux_eq]
  exact S.join_cont ω (F := fun P => P.flux ω)
    (fun P => P.flux_cont ω) (S.flux_match ω)

lemma momentum (ω : Angle) (s : ℝ) (hs : 0 < s) (hn : s ≠ S.T (sky ω)) (i : Fin 2) :
    HasDerivAt (fun t => S.complete.γ ω t i)
      (((S.X ω).A s *ᵥ (S.complete.columns ω s + S.complete.connection ω s)) i -
        P ((S.X ω).M s) (S.complete.mixed ω s) i) s := by
  rw [Complete.connection,show S.complete.X = S.X from rfl,S.X_M,S.X_A]
  refine ((S.piece ω s).flux_deriv ω (S.active hs.le) (S.open_part hs hn) i).congr_of_eventuallyEq ?_
  filter_upwards [S.piece_near hn] with t ht
  rw [S.flux_eq,ht]

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
