module

public import NullPenrose.ShearedComplete.CutAll
public import NullPenrose.ShearedComplete.CutControl
public import NullPenrose.ShearedComplete.D2Extension

/-!
# A posteriori angular regularity of the measured Maxwell profile

On the unit sky, the comparison formula has only three non-static
factors. They are the bounded scaled coframe, the gain (1+s)a/R and
a scalar 1/(1+s). Their product gives all required weighted angular
jet estimates without an assumption on Maxwell decay derivatives.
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


namespace Radiation.Cut

lemma adjugate_smul (x : V3) (r : ℝ) (M : Endo) :
    Tensor.adjugate x (r • M) = r • Tensor.adjugate x M := by
  have he : Screen.tr x (r • M) = r*Screen.tr x M := by
    simp [Screen.tr,smul_dotProduct,mul_sub,Finset.mul_sum]
  have hh : (r*Screen.tr x M) • ContinuousLinearMap.id ℝ V3 - r • M =
      r • (Screen.tr x M • ContinuousLinearMap.id ℝ V3 - M) := by module
  rw [Tensor.adjugate,Tensor.adjugate,he,hh]
  apply ContinuousLinearMap.ext
  intro u
  rw [smul_apply,tangentPart_apply,tangentPart_apply,smul_apply,
    ← tangentMap_apply,map_smul]
  rfl

lemma dual_scale (r : ℝ) (M : Endo) : dual (r • M) = r • dual M := by
  ext u i
  simp [dual_apply,Screen.trans,smul_dotProduct]


variable {A : Radiation} {S : D3Smooth} {θ : Voltage} {a : ℝ}

lemma candidate_smooth (h : ContDiff ℝ 2 A.star) {x : V3} (hx : x ∈ S2) :
    ContDiffAt ℝ 2 (candidate A S θ a) x := by
  unfold candidate
  split
  · exact contDiffAt_id.prodMk contDiffAt_const
  exact contDiffAt_id.prodMk ((contDiffAt_const (c := a^2/θ.val)).smul (vector_smooth A S hx le_rfl h))

lemma scaled (S : D3Smooth) :
    Tame S2 (fun s x => (1/(1+s)) • S.B.C S.u s x) := by
  have hT : Tame S2 (fun s _ => s / (1+s)) :=
    Tame.scalar (fun t ht => by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith))
  have hr : Tame S2 (fun s _ => 1 / (1+s)) :=
    Tame.scalar (fun t ht => by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith))
  have hu := Tame.static (g := S.u) isCompact_S2 (fun _ _ => S.delay.contDiffAt)
  have hd := Tame.of_controlled S.B.controlled isCompact_S2
  let E := ContinuousLinearMap.id ℝ V3
  let f (p : ℝ × ℝ × ℝ × Endo) := (p.1+p.2.1*p.2.2.1) • E + p.2.1 • p.2.2.2
  have hf : ContDiff ℝ 2 f := by unfold f; fun_prop
  refine ((hT.pair (hr.pair (hu.pair hd))).apply hf).congr ?_
  intro t ht x _
  filter_upwards with y
  simp only [f,E,Residual.C]
  module


def weightedModel (A : Radiation) (S : D3Smooth) (θ : Voltage) (a s : ℝ) (x : V3) :=
  let g := Compact.gain θ (Compact.params θ a s (candidate A S θ a x))
  let E := (1/(1+s)) • S.B.C S.u s x
  (1/(1+s)) • g^3 • tproj x (dual (Tensor.adjugate x E) (vector A S 0 x))

lemma weighted_eq (h : Profile A S θ a) {x : V3} (hx : x ∈ S2) {s : ℝ} (hs : 0 ≤ s) :
    weightedModel A S θ a s x = (1+s) • tproj x (A.star (s,x)) := by
  have hg : Compact.gain θ (Compact.params θ a s (candidate A S θ a x)) =
      (1+s)*(a / R θ a (impact (candidate A S θ a x)) s) := (h.sub _ hx).reciprocal_gain hs
  simp only [weightedModel,hg,adjugate_smul,dual_scale,smul_apply,
    h.wave s hs _ hx,pull,← tangentMap_apply,map_smul,smul_smul]
  congr 1
  have hh : 0 < 1+s := by positivity
  field_simp


lemma tame_model (h : Profile A S θ a) (hs : ContDiff ℝ 2 A.star) :
    Tame S2 (weightedModel A S θ a) := by
  let g := fun p : V3 × Endo × V3 =>
    tproj p.1 (dual (Tensor.adjugate p.1 p.2.1) p.2.2)
  have hg : ContDiff ℝ 2 g :=
    contDiff_tproj contDiff_fst ((smooth_dual
      (smooth_adjugate contDiff_fst contDiff_snd.fst)).clm_apply contDiff_snd.snd)
  have hx := Tame.static isCompact_S2 (g := id) (fun _ _ => contDiffAt_id)
  have hv := Tame.static isCompact_S2 (g := vector A S 0) (fun x hx =>
    vector_smooth A S hx le_rfl hs)
  have hV := (hx.pair ((scaled S).pair hv)).apply hg
  have hr : Tame S2 (fun s _ => 1 / (1+s)) :=
    Tame.scalar (fun t ht => by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith))
  have ha := Tame.gain isCompact_S2 (fun _ hx => candidate_smooth hs hx) h.sub
  exact hr.smul ((ha.apply (g := fun r : ℝ => r^3) (contDiff_id.pow 3)).smul hV)

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
