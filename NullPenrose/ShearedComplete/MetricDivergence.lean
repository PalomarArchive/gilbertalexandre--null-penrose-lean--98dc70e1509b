module

public import NullPenrose.ShearedComplete.MetricFlux

/-!
# Divergence of the metric connection flux

The raw determinant is only positive on the physical tube. A smooth
positive representative that agrees near the tube permits differentiation
on any open cap, even where a full affine level is unavailable.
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

variable (S : ScreenMetric) (h : S.NullConvergence) (W : Base → V3)
    (e : Base → ℝ) (p : V3 → ℝ) (hW : ContDiff ℝ 1 W) (he : Continuous e)
    (hp : Continuous p) (ω : ℝ × ℝ) {s : ℝ}

include hW in
lemma extend_flux :
    ∃ A : Base → V3, ContDiff ℝ 1 A ∧ ∀ z ∈ tube S.T, A =ᶠ[𝓝 z] S.rawJ W := by
  have hn : (tube S.T).Nonempty := ⟨(0,nVec 0 0),nVec_dot_self 0 0,le_rfl,
    (S.hT _ (nVec_dot_self _ _)).le⟩
  obtain ⟨g,hg,hgp,hgc⟩ := positive_near (compact_tube S.time.continuous) hn
    (k := 4) S.rawDet_C4 S.rawDet_pos
  let A := fun z : Base => (1 / Real.sqrt (g z)) • adjugate z.2 (S.q z) (W z)
  have hm : ContDiff ℝ 1 (fun z => Real.sqrt (g z)) :=
    (hg.of_le (by norm_num)).sqrt (fun z => (hgp z).ne')
  refine ⟨A, (contDiff_const.div hm (fun z => (Real.sqrt_pos.mpr (hgp z)).ne')).smul
    ((smooth_adjugate contDiff_snd (S.smooth.of_le (by norm_num))).clm_apply hW),?_⟩
  intro z hz
  filter_upwards [hgc z hz] with y hy
  simp only [A,rawJ,rawVolume,hy]

include hW in
lemma divergence_eq (hs : s ∈ Ioo 0 (S.T (nVec ω.1 ω.2))) :
    (S.coframe h).polar.fittedOptics.divergence W s ω.1 ω.2 =
      jdiv (S.rawJ W) s ω.1 ω.2 / S.rawVolume (s,nVec ω.1 ω.2) := by
  let G := (S.coframe h).polar.fittedOptics
  obtain ⟨A,hA,hnear⟩ := S.extend_flux W hW
  have hc : ContDiff ℝ 1 (G.J W) := G.J_C1 hW
    ((S.coframe h).polar.C_C2.of_le (by norm_num))
    ((S.coframe h).polar.q_C2.of_le (by norm_num))
  have he : ∀ θ φ, s < S.T (nVec θ φ) → G.J W (s,nVec θ φ) = A (s,nVec θ φ) :=
    fun θ φ ht => (S.flux_eq h W (θ,φ) ⟨hs.1.le,ht.le⟩).trans
      (hnear (s,nVec θ φ) ⟨nVec_dot_self _ _,hs.1.le,ht.le⟩).eq_of_nhds.symm
  have hz : (s,nVec ω.1 ω.2) ∈ tube S.T := ⟨nVec_dot_self _ _,Ioo_subset_Icc_self hs⟩
  have hh : jdiv A s ω.1 ω.2 = jdiv (S.rawJ W) s ω.1 ω.2 := by
    rw [jdiv,jdiv,(hnear _ hz).fderiv_eq (𝕜 := ℝ)]
  rw [GraphCoframe.divergence, S.q_volume h ω (Ioo_subset_Icc_self hs),← hh,
    jdiv_slice hc,jdiv_slice hA,
    divS_cap (contDiff_slice hc s) (contDiff_slice hA s) S.time.continuous he hs.2]

lemma square_eq (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (S.coframe h).polar.fittedOptics.square W s ω.1 ω.2 =
      S.rawJ W (s,nVec ω.1 ω.2) ⬝ᵥ W (s,nVec ω.1 ω.2) / S.rawVolume (s,nVec ω.1 ω.2) := by
  dsimp only [GraphCoframe.square]
  rw [S.flux_eq h W ω hs,S.q_volume h ω hs]

end ScreenMetric


end

end NullPenrose.ShearedFit
