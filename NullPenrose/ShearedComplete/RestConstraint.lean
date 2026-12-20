module

public import NullPenrose.ShearedComplete.RestFlux

/-!
# The affine pressure equation in every observing sky

On the equality locus the spin and torsion fluxes cancel before
taking divergence. What remains is the energy of the angular drift
and the cosmological term.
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


namespace Physical.Rest

variable {S : Physical} {O : Observer} (h : S.Rest O)
include h

lemma gradient (θ φ : ℝ) : tgrad S.u (nVec θ φ) = -S.u (nVec θ φ) • O.b (nVec θ φ) := by
  let x := nVec θ φ
  have hu : ContDiff ℝ 1 S.u := S.delay.of_le (by norm_num)
  have he := tgrad_congr_S2 (O.f_C1.mul hu) (contDiff_const (c := S.aC))
    (fun a b => h.delay _ (nVec_dot_self a b)) θ φ
  have hd : tgrad O.f x = O.f x • O.b x := Boost.grad_fac_drift O.unit O.t (nVec_dot_self _ _)
  rw [tgrad_mul O.f_C1 hu,tgrad_const,Pi.zero_apply] at he
  dsimp only at he
  rw [hd] at he
  apply (smul_right_injective _ (O.fpos x).ne')
  change O.f x • tgrad S.u x = O.f x • (-S.u x • O.b x)
  rw [smul_comm (O.f x) (-S.u x),neg_smul,← eq_neg_iff_add_eq_zero.mpr he]

variable (ω : ℝ × ℝ) {s : ℝ}

lemma flux_cancel (hs : s ∈ Ico 0 (S.X ω).T) :
    S.fitted.H (s,nVec ω.1 ω.2) + S.fitted.J S.fitted.torsion (s,nVec ω.1 ω.2) = 0 := by
  have hT := (Ico_subset_Icc_self hs).2.trans (S.graph ω).le
  rw [h.saturation.spin ω hs,h.saturation.hodge ω (Ico_subset_Icc_self hs),
    h.gradient,h.connection _ (nVec_dot_self _ _) s ⟨hs.1,hT⟩,smul_smul,← add_smul]
  rw [show 1 / (s+S.u (nVec ω.1 ω.2)) * -S.u (nVec ω.1 ω.2) +
      S.u (nVec ω.1 ω.2) / (s+S.u (nVec ω.1 ω.2)) = 0 by ring,zero_smul]

lemma div_cancel (hs : s ∈ Ico 0 (S.X ω).T) :
    jdiv S.fitted.H s ω.1 ω.2 + jdiv (S.fitted.J S.fitted.torsion) s ω.1 ω.2 = 0 := by
  let H := S.fitted.H
  let J := S.fitted.J S.fitted.torsion
  have hh : ContDiff ℝ 1 H := S.fitted_smooth.H_C1
  have hj : ContDiff ℝ 1 J := S.fitted_smooth.J_C1
  have hz : jdiv (H+J) s ω.1 ω.2 = 0 := by
    apply jdiv_zero_cap S.time.continuous (hh.add hj) (hs.2.trans_eq (S.graph ω))
    intro θ φ hT
    exact h.flux_cancel (θ,φ) ⟨hs.1,hT.trans_eq (S.graph (θ,φ)).symm⟩
  change jdiv H s ω.1 ω.2 + jdiv J s ω.1 ω.2 = 0
  rw [← hz]
  simp only [jdiv,fderiv_add (hh.differentiable one_ne_zero _) (hj.differentiable one_ne_zero _),
    _root_.add_apply,add_dotProduct]
  ring


lemma kinetic (hs : s ∈ Icc 0 (S.X ω).T) :
    let x := nVec ω.1 ω.2
    S.fitted.J S.fitted.torsion (s,x) ⬝ᵥ S.fitted.torsion (s,x) =
      (S.u x / (s+S.u x))^2 * (O.b x ⬝ᵥ O.b x) := by
  dsimp only
  let x := nVec ω.1 ω.2
  have hx := nVec_dot_self ω.1 ω.2
  have ht := h.connection x hx s ⟨hs.1,hs.2.trans (S.graph ω).le⟩
  rw [h.saturation.hodge ω hs]
  change tproj x (S.W s x) ⬝ᵥ S.W s x = _
  rw [ht,smul_dotProduct,dotProduct_comm (O.b x),← tproj_dot_tan (O.btan hx),
    ht,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  ring

lemma level_radius (hs : s ∈ Icc 0 (S.X ω).T) :
    S.fitted.rad s ω.1 ω.2 = s + S.u (nVec ω.1 ω.2) := by
  rw [GraphCoframe.rad,S.fitted.r_eq ω hs]
  exact (S.comparison_radius _ ω s).trans (h.saturation.radius ω hs.1)


lemma cross (ν : ℝ) (hs : s ∈ Ico 0 (S.X ω).T) :
    let x := nVec ω.1 ω.2
    S.fitted.cross ν s ω.1 ω.2 =
      -1 + (S.u x / (s+S.u x))^2 * (O.b x ⬝ᵥ O.b x) - 3 * ν * (s+S.u x)^2 := by
  dsimp only
  have hm := Ico_subset_Icc_self hs
  have he : S.fitted.innerMatter s ω.1 ω.2 = 0 := by
    have hk := hs.2.le.trans (S.graph ω).le
    rw [S.fitted.innerMatter_eq _ _ ⟨hs.1,hk⟩]
    exact (ite_eq_left hk).trans (h.energy _ (nVec_dot_self _ _) s ⟨hs.1,hk⟩)
  have hv : S.fitted.q (s,nVec ω.1 ω.2) = (s+S.u (nVec ω.1 ω.2))^2 :=
    h.saturation.area ω hm
  have hp := add_pos_of_nonneg_of_pos hs.1 (S.upos _ (nVec_dot_self ω.1 ω.2))
  have hd := eq_neg_iff_add_eq_zero.mpr (h.div_cancel ω hs)
  rw [FittedMomentumCone.cross,h.level_radius ω hm,he]
  dsimp only [GraphCoframe.gauss, GraphCoframe.divergence, GraphCoframe.square]
  rw [hv,hd,h.kinetic ω hm]
  field_simp
  ring

end Physical.Rest


end

end NullPenrose.ShearedFit
