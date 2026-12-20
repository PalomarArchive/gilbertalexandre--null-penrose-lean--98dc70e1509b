module

public import NullPenrose.ShearedComplete.D2Infinity

/-!
# The complete optical ray and the Jacobi atom of a one-break coframe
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

variable (S : Datum) (ω : Angle)

def X : D3Ray where
  T := S.T (sky ω)
  hT := S.time_pos ω
  cuts := {S.T (sky ω)}
  finite := finite_singleton _
  start := rfl
  first := fun _ h => le_of_eq (Eq.symm h)
  α s := plus ((S.piece ω s).M ω s)
  β s := minus ((S.piece ω s).M ω s)
  α₁ s := plus ((S.piece ω s).V ω s)
  β₁ s := minus ((S.piece ω s).V ω s)
  j s := (S.piece ω s).j ω s
  u := S.u (sky ω)
  offset := minus (S.limit ω)
  continuousOn_α :=
    (S.join_cont ω (F := fun P s => plus (P.M ω s))
      (fun P => cont_plus (P.Mc ω)) (congrArg plus (S.transmission ω).coframe)).continuousOn
  continuousOn_β :=
    (S.join_cont ω (F := fun P s => minus (P.M ω s))
      (fun P => cont_minus (P.Mc ω)) (congrArg minus (S.transmission ω).coframe)).continuousOn
  hα₁c := (cont_plus (S.inside.Vc ω)).continuousOn.congr fun _ ht => by
    rw [S.piece_left ht.2]
  hα s _ hn := (deriv_plus ((S.piece ω s).dM ω s)).congr_of_eventuallyEq
    ((S.piece_near hn).mono fun t ht => by simp only [ht])
  hβ s _ hn := (deriv_minus ((S.piece ω s).dM ω s)).congr_of_eventuallyEq
    ((S.piece_near hn).mono fun t ht => by simp only [ht])
  hdet s hs := sub_pos.mp ((Matrix2x2.det_eq _).symm ▸ (S.active hs).orientation)
  hj0 _ hs := (S.active hs).convergence
  flux := (S.join_cont ω (F := fun P s => pairing (P.M ω s) (P.V ω s))
    (fun P => P.pair_cont ω) (S.area_flux ω)).continuousOn
  second_off := by
    intro s hs hn
    have hv := (S.piece ω s).dV ω s
    refine ⟨_,_,(deriv_plus hv).congr_of_eventuallyEq
      ((S.piece_near hn).mono fun _ ht => by simp only [ht]),
      (deriv_minus hv).congr_of_eventuallyEq
      ((S.piece_near hn).mono fun _ ht => by simp only [ht]),?_,(S.piece ω s).twist ω (S.active hs.le)⟩
    have hh := (S.piece ω s).twist_second ω (S.near ω hs hn)
    rw [Matrix2x2.det_eq] at hh
    exact hh
  α_lim := by
    have h := S.conformal_limit ω
    rw [S.real_intercept ω] at h
    exact h.congr' (by
      filter_upwards [eventually_gt_atTop (S.T (sky ω))] with s hs
      rw [S.piece_right hs])
  β_lim := (S.shear_limit ω).congr' (by
    filter_upwards [eventually_gt_atTop (S.T (sky ω))] with s hs
    rw [S.piece_right hs])
  α₁_lim := (S.conformal_derivative ω).congr' (by
    filter_upwards [eventually_gt_atTop (S.T (sky ω))] with s hs
    rw [S.piece_right hs])
  β₁_lim := (S.shear_derivative ω).congr' (by
    filter_upwards [eventually_gt_atTop (S.T (sky ω))] with s hs
    rw [S.piece_right hs])

lemma X_M (s : ℝ) : (S.X ω).M s = (S.piece ω s).M ω s := ofPM_decompose _
lemma X_V (s : ℝ) : (S.X ω).Dm s = (S.piece ω s).V ω s := ofPM_decompose _
lemma X_ρ (s : ℝ) : (S.X ω).ρ s = ((S.piece ω s).M ω s).det := by
  rw [← (S.X ω).M_det,S.X_M]
lemma X_A (s : ℝ) : (S.X ω).A s = (S.piece ω s).A ω s := by
  rw [D3Ray.A,S.X_M,S.X_V,Piece.A,inverse,Matrix.mul_smul]

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
