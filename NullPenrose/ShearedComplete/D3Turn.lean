module

public import NullPenrose.ShearedComplete.D3Smooth

/-!
# Polar and adapted frames on each complete ray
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


namespace D3Ray

variable (X : D3Ray) (a : ℝ)
open Turn

/-- Rotate the tangent axes by an angle independent of the affine parameter.
The angular axes may be selected separately along each generator. -/
def rotated : D3Ray where
  T := X.T
  hT := X.hT
  cuts := X.cuts
  finite := X.finite
  start := X.start
  first := X.first
  α := X.α
  β s := phase a * X.β s
  α₁ := X.α₁
  β₁ s := phase a * X.β₁ s
  j := X.j
  u := X.u
  offset := phase a * X.offset
  continuousOn_α := X.continuousOn_α
  continuousOn_β := continuousOn_const.mul X.continuousOn_β
  hα₁c := X.hα₁c
  hα := X.hα
  hβ s hs hn := (X.hβ s hs hn).const_mul _
  hdet s hs := by rw [map_mul,norm_phase,one_mul]; exact X.hdet s hs
  hj0 := X.hj0
  flux := by simp only [phase_pair]; exact X.flux
  second_off := by
    intro s hs hn
    obtain ⟨A,B,hA,hB,hc,ht⟩ := X.second_off hs hn
    refine ⟨A,phase a * B,hA,hB.const_mul _,?_,?_⟩
    · rw [phase_pair,map_mul,norm_phase,one_mul,hc]
    · rw [phase_pair,ht]
  α_lim := X.α_lim
  β_lim := X.β_lim.const_mul _
  α₁_lim := X.α₁_lim
  β₁_lim := by
    have hh := X.β₁_lim.const_mul (phase a)
    rw [mul_zero] at hh
    exact hh.congr (fun _ => mul_left_comm _ _ _)


lemma rotated_ρ (s : ℝ) : (X.rotated a).ρ s = X.ρ s := by
  simp [ρ,rotated,norm_phase]

lemma rotated_M (s : ℝ) : (X.rotated a).M s = Turn.matrix a (X.M s) :=
  (Turn.matrix_ofPM a _ _).symm

lemma rotated_Dm (s : ℝ) : (X.rotated a).Dm s = Turn.matrix a (X.Dm s) :=
  (Turn.matrix_ofPM a _ _).symm

lemma rotated_A (s : ℝ) : (X.rotated a).A s = Turn.matrix a (X.A s) := by
  rw [A,A,M_det,M_det,rotated_ρ,rotated_M,rotated_Dm,matrix_smul,matrix_mul,matrix_adjoint]

lemma rotated_cost (s : ℝ) (W : Plane) :
    sq (Momentum.P ((X.rotated a).M s) (vec a W)) = sq (Momentum.P (X.M s) W) := by
  rw [rotated_M,vec_P,sq,sq,vec_norm]

lemma rotated_displacement (s : ℝ) (W : Plane) :
    sq (displacement ((X.rotated a).M s) (vec a W)) = sq (displacement (X.M s) W) := by
  rw [displacement,displacement,M_det,M_det,rotated_ρ,rotated_M,vec_P,← vec_smul,sq,sq,vec_norm]

end D3Ray

end RN


end

end NullPenrose.ShearedFit
