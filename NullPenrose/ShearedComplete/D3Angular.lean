module

public import NullPenrose.ShearedComplete.D3Patch

/-!
# Global angular transmission and cancellation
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


open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

lemma div_sphere_congr {F G : V3 → V3} {ω : Angle}
    (hf : DifferentiableAt ℝ F (sky ω)) (hg : DifferentiableAt ℝ G (sky ω))
    (he : ∀ η, F (sky η) = G (sky η)) :
    divS F ω.1 ω.2 = divS G ω.1 ω.2 := by
  have hz : ∀ x : V3, x ⬝ᵥ x = 1 → (F-G) x = 0 := by
    intro x hx
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    exact sub_eq_zero.mpr (he (θ,φ))
  have hh {v : V3} := NullPenrose.ShearedComplete.fderiv_eq_zero_of_sphere (v := v) hz (hf.sub hg)
    (show sky ω ⬝ᵥ sky ω = 1 from nVec_dot_self _ _)
  have hθ := hh (eθ_dot_self ω.1 ω.2) (nVec_dot_eθ _ _)
  have hφ := hh (eφ_dot_self ω.1 ω.2) (nVec_dot_eφ _ _)
  simp only [fderiv_sub hf hg,_root_.sub_apply,sub_eq_zero] at hθ hφ
  unfold sky at hθ hφ
  rw [divS,divS,hθ,hφ]

namespace Layers

variable (A : Layers) {u : V3 → ℝ} (Z : Test uncharged) (ω : Angle) {s : ℝ}

def flow (u : V3 → ℝ) (s : ℝ) (x : V3) :=
  A.B.flow Z u s x + ∑ i, Patch.clipped (A.P i) Z s x

def divergence (u : V3 → ℝ) (ω : Angle) (s : ℝ) :=
  A.B.divergence Z u ω s + ∑ i, Patch.divergence (A.P i) Z ω s


lemma flow_eq (hs : 0 ≤ s) :
    A.flow Z u s (sky ω) =
      tangentMap (sky ω) (A.C u s (sky ω) (Z.field s (sky ω))) := by
  have ht : tangentMap (sky ω) (Z.field s (sky ω)) = Z.field s (sky ω) := by
    have hh := Z.htan (sky ω) (nVec_dot_self _ _)
    simp [tangentMap_apply,tproj,Test.field,hh]
  simp only [flow,C,Residual.flow,Residual.C,Residual.tangential_apply,max_eq_left hs,
    Patch.clipped_eq _ Z ω hs,_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,
    tangentPart,ContinuousLinearMap.comp_apply,map_add,map_smul,_root_.sum_apply,
    map_sum,ht]

lemma derivative (hu : ContDiff ℝ 2 u) (h : A.RegularAt (sky ω) s) :
    HasFDerivAt (A.flow Z u s)
      (fderiv ℝ (A.B.flow Z u s) (sky ω) + ∑ i, Patch.jet (A.P i) Z ω s) (sky ω) :=
  ((A.B.regular Z hu).diff s _ (Z.domain ω).lt).hasFDerivAt.fun_add
    (HasFDerivAt.fun_sum (fun i _ => Patch.derivative (A.P i) Z ω (h i)))

lemma divergence_eq (hu : ContDiff ℝ 2 u) (h : A.RegularAt (sky ω) s) :
    divS (A.flow Z u s) ω.1 ω.2 = A.divergence Z u ω s := by
  have hd := (A.derivative Z ω hu h).fderiv
  change fderiv ℝ _ (sky ω) (axes ω 0) ⬝ᵥ axes ω 0 +
    fderiv ℝ _ (sky ω) (axes ω 1) ⬝ᵥ axes ω 1 = _
  rw [hd,divergence]
  simp only [Patch.divergence_eq,_root_.add_apply,_root_.sum_apply,
    add_dotProduct,sum_dotProduct,Finset.sum_add_distrib]
  rw [show A.B.divergence Z u ω s =
    fderiv ℝ (A.B.flow Z u s) (sky ω) (axes ω 0) ⬝ᵥ axes ω 0 +
    fderiv ℝ (A.B.flow Z u s) (sky ω) (axes ω 1) ⬝ᵥ axes ω 1 from rfl]
  ring


lemma transport (hu : ContDiff ℝ 2 u) :
    (∀ ω, IntegrableOn (A.divergence Z u ω) (Ioi 0)) ∧
    HasMean (fun ω => ∫ s in Ioi (0:ℝ), A.divergence Z u ω s) 0 := by
  obtain ⟨hi,hm⟩ := A.B.transport Z hu
  have hP (ω : Angle) :
      IntegrableOn (fun s => ∑ i, Patch.divergence (A.P i) Z ω s) (Ioi 0) :=
    integrable_finsetSum _ (fun i _ => Patch.radial (A.P i) Z ω)
  have hQ : HasMean (fun ω => ∑ i, ∫ s in Ioi (0:ℝ), Patch.divergence (A.P i) Z ω s) 0 := by
    refine ⟨integrable_finsetSum _ (fun i _ => (Patch.mean (A.P i) Z).1),?_⟩
    rw [integral_finsetSum _ (fun i _ => (Patch.mean (A.P i) Z).1)]
    exact Finset.sum_eq_zero (fun i _ => (Patch.mean (A.P i) Z).2)
  refine ⟨fun ω => (hi ω).fun_add (hP ω),(hm.add hQ).congr (fun ω => ?_) (by ring)⟩
  simp only [divergence]
  rw [integral_add (hi ω) (hP ω),integral_finsetSum _
    (fun i _ => Patch.radial (A.P i) Z ω)]

end Layers


namespace Layered

variable (S : Layered) (Z : Test uncharged) (ω : Angle) {s : ℝ}

def current (s : ℝ) (x : V3) := S.atlas.C S.u s x (Z.field s x)

lemma flow_eq (hs : 0 ≤ s) :
    S.current Z s (sky ω) = S.atlas.flow Z S.u s (sky ω) := by
  have he := Turn.represents (Z.angle ω) (S.realize ω s hs)
  have ht : S.current Z s (sky ω) ⬝ᵥ sky ω = 0 := by
    rw [current,Z.field_at,map_smul,smul_dotProduct]
    exact (congrArg _ (he.tangent 0)).trans (smul_zero _)
  rw [S.atlas.flow_eq Z ω hs,tangentMap_apply,tproj,← current,ht,zero_smul,sub_zero]

lemma angular_eq (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    S.toComplete.angular Z ω s = S.atlas.divergence Z S.u ω s := by
  have hr := S.regularAt ω hn
  have hd := S.atlas.differentiable S.delay hr
  have he : Represents (Z.basis ω) (sky ω) (S.atlas.C S.u s (sky ω))
      ((S.toComplete.beam Z ω).M s) := by
    rw [S.toComplete.beam_M]
    exact Turn.represents (Z.angle ω) (S.realize ω s hs.le)
  have hh := Z.div_linear ω hs.le hd he
  rw [S.atlas.col_turn S.delay Z ω hr,← S.jet ω s hs hn] at hh
  rw [Complete.angular,Beam.drift,Beam.κ,Beam.K,S.toComplete.beam_y]
  refine hh.symm.trans ?_
  rw [← S.atlas.divergence_eq Z ω S.delay hr]
  exact div_sphere_congr (ω := ω) (hd.clm_apply (Z.field_diff ω hs.le))
    (S.atlas.derivative Z ω S.delay hr).differentiableAt (fun η => S.flow_eq Z η hs.le)


lemma angular_ae :
    S.toComplete.angular Z ω =ᵐ[MeasureTheory.volume.restrict (Ioi 0)]
      S.atlas.divergence Z S.u ω := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_off_finite (S.X ω).finite]
    with t ht hn using S.angular_eq Z ω ht hn

/-- The transport pairing vanishes for all impact vectors. The Fubini
argument applies only to the complete smooth end. On each graph, the
endpoint term is zero before taking the spherical integral. -/
theorem cancellation : S.toComplete.Cancellation where
  initial := S.initial
  slow := S.slow
  radial Z ω := ((S.atlas.transport Z S.delay).1 ω).congr (S.angular_ae Z ω).symm
  zero Z := (S.atlas.transport Z S.delay).2.congr
    (fun ω => integral_congr_ae (S.angular_ae Z ω).symm) rfl

end Layered


theorem D3Smooth.cancellation (S : D3Smooth) : S.toComplete.Cancellation :=
  S.layered.cancellation

end RN


end

end NullPenrose.ShearedFit
