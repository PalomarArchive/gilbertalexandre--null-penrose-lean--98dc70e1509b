module

public import NullPenrose.ShearedComplete.MetricDivergence

/-!
# Finite cross-focusing and uniqueness of the level pressure

A continuous physical pressure satisfying the differential constraint
on the open segment agrees at every point of the closed segment with
the pressure integrated from its initial value.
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


namespace ScreenMetric

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))

/-- The physical cone obtained by supplying just the initial value of
the given level pressure. -/
def induced : Physical :=
  (S.sheet W e (fun x => p (0,x)) hW he
    (hp.comp (continuous_const.prodMk continuous_id)) hd hp₀).physical

lemma induced_area : (S.induced W e p hW he hp hd hp₀).aC = S.aC :=
  S.physical_area _ _ _ _ _ _ _ _

/-- Right side of the cross-focusing equation for the density times
the fixed-level transverse expansion. -/
def rawCross (K : ℝ → ℝ → ℝ → ℝ) (W : Base → V3) (e : Base → ℝ) (ν s θ φ : ℝ) : ℝ :=
  let z := (s,nVec θ φ)
  let V := S.rawVolume z
  V * (-K s θ φ + jdiv (S.rawJ W) s θ φ / V + S.rawJ W z ⬝ᵥ W z / V + e z - 3 * ν)

/-- Differential cross-focusing on the original characteristic sheet. -/
def Cross (K : ℝ → ℝ → ℝ → ℝ) (W : Base → V3) (e p : Base → ℝ) (ν : ℝ) : Prop :=
  ∀ s θ φ, s ∈ Ioo 0 (S.T (nVec θ φ)) →
    HasDerivAt (fun t => S.rawVolume (t,nVec θ φ) * p (t,nVec θ φ))
      (S.rawCross K W e ν s θ φ) s

variable (K : ℝ → ℝ → ℝ → ℝ) (ν : ℝ)
    (hK : ∀ s θ φ, s ∈ Ioo 0 (S.T (nVec θ φ)) →
      K s θ φ = (S.coframe (S.convergence hd)).polar.fittedOptics.gauss s θ φ)
    (hc : S.Cross K W e p ν)

include hK

lemma cross_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (S.T (nVec ω.1 ω.2))) :
    (S.induced W e p hW he hp hd hp₀).fitted.cross ν s ω.1 ω.2 = S.rawCross K W e ν s ω.1 ω.2 := by
  let G := (S.induced W e p hW he hp hd hp₀).fitted
  let F := (S.coframe (S.convergence hd)).polar.fittedOptics
  have hm := Ioo_subset_Icc_self hs
  have ht : G.innerMatter s ω.1 ω.2 = e (s,nVec ω.1 ω.2) :=
    (G.innerMatter_eq _ _ hm).trans (ite_eq_left hm.2)
  rw [FittedMomentumCone.cross,ht]
  change F.rad s ω.1 ω.2 ^ 2 * (-F.gauss s ω.1 ω.2 + F.divergence W s ω.1 ω.2 +
    F.square W s ω.1 ω.2 + e (s,nVec ω.1 ω.2) - 3 * ν) = _
  rw [S.rad_sq _ ω hm,S.divergence_eq _ W hW ω hs,S.square_eq _ W ω hm,← hK _ _ _ hs]
  rfl

include hc

theorem pressure_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (S.induced W e p hW he hp hd hp₀).fitted.levelP ν s ω.1 ω.2 = p (s,nVec ω.1 ω.2) := by
  let P := S.induced W e p hW he hp hd hp₀
  let G := P.fitted
  let f := fun t => S.rawVolume (t,nVec ω.1 ω.2) * p (t,nVec ω.1 ω.2)
  let g := fun t => G.cross ν t ω.1 ω.2
  have hf : Continuous f := (S.rawDet_C4.continuous.sqrt.mul hp).comp
    (continuous_id.prodMk continuous_const)
  have hg : Continuous g :=
    Continuous.comp (g := fun z : ℝ × ℝ × ℝ => G.cross ν z.1 z.2.1 z.2.2)
      (f := fun t => (t,ω)) (FittedMomentumCone.cross_cont (K := G) P.fitted_smooth ν)
      (continuous_id.prodMk (continuous_const (y := ω)))
  have hfg (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt f (g t) t := by
    have ht' : t ∈ Ioo 0 (S.T (nVec ω.1 ω.2)) := ⟨ht.1,ht.2.trans_le hs.2⟩
    exact (hc _ _ _ ht').congr_deriv (S.cross_eq W e p hW he hp hd hp₀ K ν hK ω ht').symm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hf.continuousOn
    hfg (hg.intervalIntegrable 0 s)
  have hr (t : ℝ) (ht : t ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
      G.rad t ω.1 ω.2 ^ 2 = S.rawVolume (t,nVec ω.1 ω.2) :=
    S.rad_sq (S.convergence hd) ω ht
  change (G.rad 0 ω.1 ω.2 ^ 2 * p (0,nVec ω.1 ω.2) + ∫ t in (0:ℝ)..s, g t) /
      G.rad s ω.1 ω.2 ^ 2 = _
  rw [hr _ hs,hr _ ⟨le_rfl,hs.1.trans hs.2⟩,hFTC]
  change (f 0 + (f s - f 0)) / _ = _
  rw [add_sub_cancel]
  exact mul_div_cancel_left₀ _ (S.rawVolume_pos ω hs).ne'

end ScreenMetric


end

end NullPenrose.ShearedFit
