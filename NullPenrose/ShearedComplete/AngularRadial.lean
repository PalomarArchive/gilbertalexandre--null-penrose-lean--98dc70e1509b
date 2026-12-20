module

public import NullPenrose.ShearedComplete.AngularJets

/-!
# Commutation of the angular and radial derivatives

The round projections are independent of the affine parameter. Symmetry of
the second derivative of the projected tensor gives the commutator equality
without differentiating the chosen polar frame.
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

namespace Angular

lemma radial_restrict {M : Base → Endo} (h : ContDiff ℝ 1 M) :
    radial (restrict M) = restrict (radial M) := by
  funext z
  rcases z with ⟨s,x⟩
  have ha := radial_deriv ((smooth h).differentiable one_ne_zero (s,x))
  have hb := radial_deriv (h.differentiable one_ne_zero (s,x))
  have hc := hasDerivAt_const s (tangentMap x)
  have he := ha.unique (hc.clm_comp (hb.clm_comp hc))
  simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add,add_zero]
    at he
  exact he

lemma angular_deriv_eq {M : Base → Endo} (h : ContDiff ℝ 1 M)
    (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    angularJet M ω s i =
    block (axes ω) (fderiv ℝ (restrict M) (s,nVec ω.1 ω.2) (0,axes ω i)) :=
  congrArg (block (axes ω)) (fderiv_slice ((smooth h).differentiable one_ne_zero
    (s,nVec ω.1 ω.2)) _)

lemma radial_fderiv {M : Base → Endo} (h : ContDiff ℝ 2 M)
    (z : Base) (v : Base) :
    fderiv ℝ (radial M) z v = fderiv ℝ (fderiv ℝ M) z (1,0) v := by
  have hf := h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  rw [show radial M = (fun y => fderiv ℝ M y ((fun _ : Base => ((1,0) : Base)) y)) from rfl,
    fderiv_clm_apply (hf.differentiable one_ne_zero _)
      (differentiableAt_const ((1,0) : Base))]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
  exact (h.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) v (1,0)

lemma radial_angular {M : Base → Endo} (h : ContDiff ℝ 2 M)
    (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    HasMatrixDerivAt (fun t => angularJet M ω t i) (angularJet (radial M) ω s i) s := by
  let x := nVec ω.1 ω.2
  let v : Base := (0,axes ω i)
  have h1 : ContDiff ℝ 1 M := h.of_le (by norm_num)
  have hf := (smooth h).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd := (radial_deriv (hf.differentiable one_ne_zero (s,x))).clm_apply
    (hasDerivAt_const s v)
  rw [map_zero,add_zero] at hd
  rw [angular_deriv_eq (radial_C1 h), ← radial_restrict h1, radial_fderiv (smooth h)]
  exact (deriv_block hd (axes ω)).congr (fun _ => (angular_deriv_eq h1 ω _ i).symm)

lemma angular_cont {M : Base → Endo} (h : ContDiff ℝ 1 M) (ω : ℝ × ℝ)
    (i j k : Fin 2) : Continuous (fun s => angularJet M ω s i j k) := by
  simp_rw [angular_deriv_eq h]
  have hc := ((smooth h).continuous_fderiv one_ne_zero).comp
    (continuous_id.prodMk (continuous_const (y := nVec ω.1 ω.2)))
  exact ((hc.clm_apply continuous_const).clm_apply continuous_const).dotProduct continuous_const

end Angular


end

end NullPenrose.ShearedFit
