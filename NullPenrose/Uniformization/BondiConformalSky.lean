module

public import NullPenrose.Uniformization.BondiConformalComplex

/-!
# Regularity of conformal maps of the round sphere

In each pair of stereographic charts the coordinate transition is a
continuously differentiable conformal map of the complex plane. This
gives a smooth representative on the sphere, including both poles.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace NullPenrose.Uniformization.Global

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace ComplexConjugate
open Complex
open CK.Chart (point point_unit)

namespace ConformalSky

open CK.Chart (speed)

structure Stereo where
  q : ℂ → V3
  index : V3 → ℂ
  patch : Set V3
  open_patch : IsOpen patch
  regular : ContDiff ℝ ∞ q
  inverse_regular : ∀ x ∈ patch, ContDiffAt ℝ ∞ index x
  unit : ∀ z, q z ⬝ᵥ q z = 1
  tangent : ∀ z u, fderiv ℝ q z u ⬝ᵥ q z = 0
  metric : ∀ z u v, fderiv ℝ q z u ⬝ᵥ fderiv ℝ q z v = speed z * planeDot u v
  recover : ∀ x, x ⬝ᵥ x = 1 → x ∈ patch → q (index x) = x

def finite : Stereo where
  q := point
  index := label
  patch := {x | away x}
  open_patch := away_open
  regular := point_smooth
  inverse_regular := fun _ h => label_smooth h
  unit := point_unit
  tangent := dpoint_tangent
  metric := dot_dpoint
  recover := fun _ => point_label

def pole : Stereo where
  q := other
  index := northLabel
  patch := {x | away (flip x)}
  open_patch := away_open.preimage flip_smooth.continuous
  regular := other_smooth
  inverse_regular := fun x h => (label_smooth h).comp x flip_smooth.contDiffAt
  unit := other_unit
  tangent := by
    intro z u
    rw [dother]
    change flip _ ⬝ᵥ flip (point z) = 0
    rw [flip_dot,dpoint_tangent]
  metric := by
    intro z u v
    rw [dother,dother,flip_dot,dot_dpoint]
  recover := fun _ => other_northLabel

lemma exists_stereo {x : V3} (hx : x ⬝ᵥ x = 1) : ∃ H : Stereo, x ∈ H.patch := by
  by_cases hn : x = pt north
  · exact ⟨pole,hn.symm ▸ (show pt north ∈ pole.patch from north_away)⟩
  exact ⟨finite,(away_iff hx).mpr hn⟩

structure Similarity (F : V3 → V3) : Prop where
  unit : ∀ x, x ⬝ᵥ x = 1 → F x ⬝ᵥ F x = 1
  regular : ∀ x, x ⬝ᵥ x = 1 → ContDiffAt ℝ 1 F x
  metric : ∀ x, x ⬝ᵥ x = 1 → IsothermalAt (fun _ => ContinuousLinearMap.id ℝ V3) F x

namespace Similarity

variable {F : V3 → V3} (h : Similarity F) (A B : Stereo)
include h

lemma transition {z : ℂ} (hz : F (A.q z) ∈ B.patch) :
    ConformalAt (B.index ∘ F ∘ A.q) z := by
  let f := B.index ∘ F ∘ A.q
  have hd := (h.regular _ (A.unit z)).differentiableAt one_ne_zero
  have ha := A.regular.differentiable (by simp) z
  have hh := hd.comp z ha
  have hb := (B.inverse_regular _ hz).differentiableAt (by simp)
  have he : B.q ∘ f =ᶠ[𝓝 z] F ∘ A.q := by
    filter_upwards [hh.continuousAt.eventually (B.open_patch.mem_nhds hz)] with w hw
    exact B.recover _ (h.unit _ (A.unit w)) hw
  have eq := he.fderiv_eq (𝕜 := ℝ)
  have hf : DifferentiableAt ℝ f z := hb.comp z hh
  rw [fderiv_comp _ (B.regular.differentiable (by simp) _) hf,
    fderiv_comp _ hd ha] at eq
  obtain ⟨c,hc,hg⟩ := h.metric _ (A.unit z)
  have h₀ := speed_pos z
  have h₁ := speed_pos (f z)
  apply conformalAt_iff'.mpr
  refine ⟨c * speed z / speed (f z),by positivity,fun u v => ?_⟩
  have hu := DFunLike.congr_fun eq u
  have hv := DFunLike.congr_fun eq v
  simp only [ContinuousLinearMap.comp_apply] at hu hv
  rw [inner_plane,inner_plane]
  change planeDot (fderiv ℝ f z u) (fderiv ℝ f z v) = _
  rw [div_mul_eq_mul_div,eq_div_iff h₁.ne',mul_comm,← B.metric,hu,hv]
  simpa only [ContinuousLinearMap.id_apply,A.metric,mul_assoc] using
    hg _ _ (A.tangent z u) (A.tangent z v)

lemma chart (z : ℂ) : ContDiffAt ℝ ∞ (F ∘ A.q) z := by
  obtain ⟨B,hB⟩ := exists_stereo (h.unit _ (A.unit z))
  have hd := (h.regular _ (A.unit z)).comp z (A.regular.contDiffAt.of_le (by simp))
  have hm := hd.continuousAt.eventually (B.open_patch.mem_nhds hB)
  have ht := complex_smooth (((B.inverse_regular _ hB).of_le (by simp)).comp z hd)
    (hm.mono fun _ hw => h.transition A B hw)
  refine (B.regular.contDiffAt.comp z ht).congr_of_eventuallyEq ?_
  filter_upwards [hm] with w hw
  exact (B.recover _ (h.unit _ (A.unit w)) hw).symm

lemma representative (k : ℕ) : ContDiff ℝ k (ambient (fun x => F (pt x))) := by
  apply ambient_smooth
  intro x hx
  obtain ⟨B,hB⟩ := exists_stereo (nrm_dot_self hx)
  have hd : ContDiffAt ℝ k nrm x := contDiffAt_nrm hx
  have hi := ((B.inverse_regular _ hB).of_le (by simp)).comp x hd
  refine (((h.chart B _).of_le (by simp)).comp x hi).congr_of_eventuallyEq ?_
  have hn : ∀ᶠ y in 𝓝 x, y ⬝ᵥ y ≠ 0 :=
    (contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_ne hx
  filter_upwards [hn,hd.continuousAt.eventually (B.open_patch.mem_nhds hB)] with y hy hy'
  simp only [comp_apply,pt_radialSph hy,B.recover _ (nrm_dot_self hy) hy']

end Similarity
end ConformalSky

end NullPenrose.Uniformization.Global
end
