module

public import NullPenrose.Uniformization.FGWarpedAreal

/-!
# One Gaussian inverse for a full radial end

The areal map may have distant inverse branches. Select a root in a
strip of width proportional to the transverse displacement. The inverse
function theorem supplies such a root near each point of the null sheet.
The strip forces every selection to coincide there with the smooth local
inverse, giving one chart for all large radii.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd.Warped

namespace Mass

variable (P : Mass)

lemma local_root (s : ℝ) :
    ∃ g : Pair → Pair, ContDiffAt ℝ 6 g (P.a+s,0) ∧ g (P.a+s,0) = (s,0) ∧
      (∀ᶠ p in 𝓝 (P.a+s,0), P.forward (g p) = p) ∧
      (∀ᶠ q in 𝓝 (s,0), g (P.forward q) = q) := by
  let L := triangular (P.potential (P.a+s)/2)
  have he : fderiv ℝ P.forward (s,0) = (L : Pair →L[ℝ] Pair) := by
    refine ContinuousLinearMap.ext (fun v => ?_)
    rw [P.forward_d]
    change _ = (v.1 - P.potential (P.a+s)/2*v.2,v.2)
    simp
  have hd : HasFDerivAt P.forward (L : Pair →L[ℝ] Pair) (s,0) :=
    he ▸ (P.forward_smooth.differentiable (by simp) _).hasFDerivAt
  have hc : ContDiffAt ℝ 6 P.forward (s,0) := P.forward_smooth.contDiffAt.of_le (by simp)
  have hf := hc.hasStrictFDerivAt hd (by norm_num)
  rw [show (P.a+s,(0:ℝ)) = P.forward (s,0) by simp [forward,radius_sheet]]
  exact ⟨_,hc.to_localInverse hd (by norm_num),hf.eventually_left_inverse.self_of_nhds,
    hf.eventually_right_inverse,hf.eventually_left_inverse⟩

def width (p : Pair) := |p.2| * (|P.potential p.1|+1)

lemma width_cont : Continuous P.width := continuous_snd.abs.mul
  ((P.potential_smooth.continuous.comp continuous_fst).abs.add continuous_const)

def Branch (p q : Pair) : Prop :=
  P.forward q = p ∧ |q.1 - (p.1-P.a)| ≤ P.width p

def root (p : Pair) : Pair := by
  classical
  exact if h : ∃ q, P.Branch p q then h.choose else (p.1-P.a,p.2)

lemma root_branch (s : ℝ) : ∀ᶠ p in 𝓝 (P.a+s,0), P.Branch p (P.root p) := by
  classical
  obtain ⟨g,hg,h₀,he,_⟩ := P.local_root s
  have hl : ContinuousAt (fun p => |P.potential (P.a+(g p).1)|) (P.a+s,0) :=
    (P.potential_smooth.continuous.continuousAt.comp
      (continuousAt_const.add hg.continuousAt.fst)).abs
  have hr : Continuous (fun p : Pair => |P.potential p.1|+1) :=
    (P.potential_smooth.continuous.comp continuous_fst).abs.add continuous_const
  have hb := hl.eventually_lt hr.continuousAt (by rw [h₀]; simp)
  filter_upwards [he,hb] with p hp h
  have hf : P.Branch p (g p) := by
    refine ⟨hp,?_⟩
    have hq : (g p).2 = p.2 := by exact (congrArg Prod.snd hp : (P.forward (g p)).2 = p.2)
    have ht : P.a+(g p).1 - (g p).2 * P.potential (P.a+(g p).1)/2 = p.1 :=
      congrArg Prod.fst hp
    rw [hq] at ht
    rw [show (g p).1 - (p.1-P.a) = p.2 * P.potential (P.a+(g p).1)/2 by linarith,
      abs_div,abs_mul,width]
    have hi := mul_le_mul_of_nonneg_left h.le (abs_nonneg p.2)
    rw [abs_of_pos (show 0 < (2 : ℝ) by norm_num)]
    linarith [show 0 ≤ |p.2| * |P.potential (P.a+(g p).1)| by positivity]
  have hm : ∃ q, P.Branch p q := ⟨_,hf⟩
  rw [root,dite_eq_left hm]
  exact hm.choose_spec

lemma root_tendsto (s : ℝ) : Tendsto P.root (𝓝 (P.a+s,0)) (𝓝 (s,0)) := by
  have h₀ : P.width (P.a+s,0) = 0 := by simp [width]
  have h₁ := (continuous_fst.sub (continuous_const (y := P.a))).sub P.width_cont
  have h₂ := (continuous_fst.sub (continuous_const (y := P.a))).add P.width_cont
  have hl : Tendsto (fun p => p.1-P.a-P.width p) (𝓝 (P.a+s,0)) (𝓝 s) := by
    simpa [h₀] using! h₁.tendsto (P.a+s,0)
  have hr : Tendsto (fun p => p.1-P.a+P.width p) (𝓝 (P.a+s,0)) (𝓝 s) := by
    simpa [h₀] using! h₂.tendsto (P.a+s,0)
  have hc : Tendsto (fun p => (P.root p).1) (𝓝 (P.a+s,0)) (𝓝 s) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
    · filter_upwards [P.root_branch s] with p hp
      linarith [(abs_le.mp hp.2).1]
    · filter_upwards [P.root_branch s] with p hp
      linarith [(abs_le.mp hp.2).2]
  have hd : Tendsto (fun p => (P.root p).2) (𝓝 (P.a+s,0)) (𝓝 (0:ℝ)) := by
    refine (continuous_snd.tendsto ((P.a+s,0) : Pair)).congr' ?_
    filter_upwards [P.root_branch s] with p hp
    have he := congrArg Prod.snd hp.1
    exact he.symm
  exact hc.prodMk_nhds hd

theorem root_smooth (s : ℝ) : ContDiffAt ℝ 6 P.root (P.a+s,0) := by
  obtain ⟨g,hg,_,_,he⟩ := P.local_root s
  apply hg.congr_of_eventuallyEq
  filter_upwards [(P.root_tendsto s).eventually he,P.root_branch s] with p hp ht
  rw [ht.1] at hp
  exact hp.symm

lemma root_left (s : ℝ) : ∀ᶠ q in 𝓝 (s,0), P.root (P.forward q) = q := by
  obtain ⟨g,_,_,_,he⟩ := P.local_root s
  have ht : Tendsto P.forward (𝓝 (s,0)) (𝓝 (P.a+s,0)) := by
    simpa [forward,radius_sheet] using P.forward_smooth.continuous.tendsto (s,0)
  filter_upwards [he,ht.eventually (P.root_branch s),
    ht.eventually ((P.root_tendsto s).eventually he)] with q hq h₁ h₂
  rw [h₁.1,hq] at h₂
  exact h₂.symm

end Mass
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
