module

public import NullPenrose.ShearedComplete.D2Coefficients
public import NullPenrose.ShearedComplete.D2Momentum

/-!
# Factorization of a genuine moving coframe break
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


namespace Datum

variable (S : Datum)

def shape : Shape where
  T := S.T
  D := graphSlope (S.outside.C - S.inside.C) S.T
  time := S.time
  positive := S.positive
  smooth := graphSlope_smooth (S.outside.C_smooth.sub S.inside.C_smooth) S.time

def atlas : Layers := ⟨S.base,1,fun _ => S.shape⟩

lemma coeff_eq {x : V3} (hx : x ∈ S2) :
    S.inside.coefficient (S.T x,x) = S.outside.coefficient (S.T x,x) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  let U := axes (θ,φ)
  let y := nVec θ φ
  let z := (S.T y,y)
  have h : block U (S.inside.residue z) = block U (S.outside.residue z) := by
    rw [Piece.residue,Piece.residue,block_sub,block_sub]
    exact congrArg (fun M => M - _) (S.transmission (θ,φ)).coframe
  have h' : Screen.tr y (S.inside.residue z) = Screen.tr y (S.outside.residue z) :=
    (tr_block (axes_frame (θ,φ)) _).trans
      ((congrArg Matrix.trace h).trans (tr_block (axes_frame (θ,φ)) _).symm)
  rw [Piece.coefficient,Piece.coefficient,Extension.lift_eq _ hx,Extension.lift_eq _ hx]
  unfold Tensor.adjugate
  apply Angular.tangent_ext (axes_frame (θ,φ))
  rw [block_sub,block_sub,h,h']


lemma factorization {x : V3} (hx : x ∈ S2) (s : ℝ) :
    S.inside.C (s,x) = S.outside.C (s,x) + (S.T x-s) • S.shape.D s x := by
  have hd := graphSlope_eq (S.outside.C_smooth.sub S.inside.C_smooth) S.T s x
  have he : S.inside.C (S.T x,x) = S.outside.C (S.T x,x) := by
    rw [Piece.C,Piece.C,S.coeff_eq hx]
  simp only [he,sub_self,sub_zero] at hd
  have hv : (s - S.T x) • S.shape.D s x = _ := hd
  linear_combination (norm := module) hv

lemma expansion {x : V3} (hx : x ∈ S2) (s : ℝ) :
    S.atlas.C S.u s x = (S.atPoint (s,x)).C (s,x) := by
  change S.base.C S.u s x + (∑ _i : Fin 1, Layers.step S.shape s x) =
    (if s ≤ S.T x then S.inside else S.outside).C (s,x)
  rw [S.base_eq,Fin.sum_univ_one,Layers.step]
  change S.outside.C (s,x) + max 0 (S.T x - s) • S.shape.D s x = _
  split
  · rename_i he
    rw [max_eq_right (sub_nonneg.mpr he)]
    exact (S.factorization hx s).symm
  · rename_i he
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge he)),zero_smul,add_zero]


lemma branch_eq {ω : Angle} {s : ℝ} (hn : s ≠ S.T (sky ω))
    {x : V3} (hx : x ∈ S2) :
    S.atlas.branch S.u (sky ω) s x = (S.piece ω s).C (s,x) := by
  change S.base.C S.u s x + (∑ _i : Fin 1, if s < S.T (sky ω) then
    (S.T x - s) • S.shape.D s x else 0) = _
  rw [S.base_eq,Fin.sum_univ_one]
  rcases lt_or_gt_of_ne hn with h|h
  · rw [ite_eq_left h,S.piece_left h.le,S.factorization hx]
  rw [ite_eq_right h.not_gt,S.piece_right h,add_zero]

lemma jet_eq {ω : Angle} {s : ℝ} (hn : s ≠ S.T (sky ω)) :
    S.atlas.col S.u ω s = S.complete.columns ω s := by
  have h : S.atlas.RegularAt (sky ω) s := fun _ => hn
  change L (Momentum.jet (axes ω) (sky ω) (S.atlas.C S.u s)) = L ((S.piece ω s).D ω s)
  rw [← (S.piece ω s).C_jet]
  congr 1
  funext i
  have hi : axes ω i ⬝ᵥ axes ω i = 1 :=
    (Tensor.unit (axes_frame ω) i i).trans (Matrix.one_apply_eq i)
  have hx : nVec ω.1 ω.2 ⬝ᵥ axes ω i = 0 :=
    (dotProduct_comm _ _).trans (Screen.tangent (axes_frame ω) i)
  have he := fderiv_cap (T := fun _ => 1)
    ((S.atlas.smooth_branch S.delay (sky ω) s).of_le (by norm_num))
    (contDiff_slice ((S.piece ω s).C_smooth.of_le (by norm_num)) s)
    continuous_const (fun θ φ _ => S.branch_eq hn (nVec_dot_self θ φ)) zero_lt_one hi hx
  unfold Momentum.jet
  unfold sky at he
  rw [(S.atlas.branch_near h (u := S.u)).fderiv_eq,sky,he]

def layered : Layered where
  toComplete := S.complete
  atlas := S.atlas
  cuts _ _ := rfl
  realize ω s _ := by
    change Represents (axes ω) (sky ω) (S.atlas.C S.u s (sky ω)) ((S.X ω).M s)
    rw [S.expansion (show sky ω ∈ S2 from nVec_dot_self ω.1 ω.2),S.X_M]
    exact (S.piece ω s).C_rep ω s
  jet _ _ _ hn := (S.jet_eq hn).symm

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
