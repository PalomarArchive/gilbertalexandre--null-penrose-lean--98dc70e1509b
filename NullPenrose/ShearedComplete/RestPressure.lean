module

public import NullPenrose.ShearedComplete.RestConstraint

/-!
# Transverse expansion in the original affine sky at equality

At equality the transverse pressure is fixed on every level of the
original parameter. The term involving the angular drift vanishes when
the observer is already at rest.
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


def affineTrace (ν u b2 s : ℝ) : ℝ :=
  -s + (u*s/(s+u))*b2 - ν*((s+u)^3-u^3)

lemma affineTrace_zero (ν u b2 : ℝ) : affineTrace ν u b2 0 = 0 := by
  simp [affineTrace]

lemma affineTrace_deriv (ν u b2 s : ℝ) (hu : 0 < u) (hs : 0 ≤ s) :
    HasDerivAt (affineTrace ν u b2)
      (-1 + (u/(s+u))^2*b2 - 3*ν*(s+u)^2) s := by
  have hr := add_pos_of_nonneg_of_pos hs hu
  have hi := hasDerivAt_id' s
  have hd := hi.add_const u
  have hq := (((hi.const_mul u).div hd hr.ne').mul_const b2)
  refine ((hi.neg.add hq).sub (((hd.pow 3).sub_const (u^3)).const_mul ν)).congr_deriv ?_
  field_simp
  ring

namespace Physical.Rest

variable {S : Physical} {O : Observer} (h : S.Rest O)
include h

theorem scaled_pressure (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let x := nVec ω.1 ω.2
    S.fitted.scaledPressure ν s ω.1 ω.2 = affineTrace ν (S.u x) (O.b x ⬝ᵥ O.b x) s := by
  dsimp only
  let x := nVec ω.1 ω.2
  let f := affineTrace ν (S.u x) (O.b x ⬝ᵥ O.b x)
  let g := fun t => S.fitted.cross ν t ω.1 ω.2
  have hu := S.upos x (nVec_dot_self _ _)
  have hf : ContinuousOn f (Icc 0 s) :=
    continuousOn_of_forall_continuousAt fun t ht =>
      (affineTrace_deriv ν (S.u x) _ t hu ht.1).continuousAt
  have hg : Continuous g :=
    Continuous.comp (g := fun z : ℝ × ℝ × ℝ => S.fitted.cross ν z.1 z.2.1 z.2.2)
      (f := fun t => (t,ω)) (FittedMomentumCone.cross_cont (K := S.fitted) S.fitted_smooth ν)
      (continuous_id.prodMk (continuous_const (y := ω)))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt f (g t) t :=
    (affineTrace_deriv ν (S.u x) _ t hu ht.1.le).congr_deriv
      (h.cross ω ν ⟨ht.1.le,ht.2.trans_le hs.2⟩).symm
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hf hd
    (hg.intervalIntegrable 0 s)
  have hz : f 0 = 0 := affineTrace_zero _ _ _
  rw [FittedMomentumCone.scaledPressure,show S.fitted.p (nVec ω.1 ω.2) = 0 from
    h.pressure _ (nVec_dot_self _ _),mul_zero,zero_add]
  exact he.trans (by rw [hz,sub_zero])

theorem pressure_formula (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let x := nVec ω.1 ω.2
    S.fitted.levelP ν s ω.1 ω.2 =
      affineTrace ν (S.u x) (O.b x ⬝ᵥ O.b x) s / (s+S.u x)^2 := by
  dsimp only
  rw [FittedMomentumCone.levelP,h.scaled_pressure ν ω hs,h.level_radius ω hs]

end Physical.Rest


end

end NullPenrose.ShearedFit
