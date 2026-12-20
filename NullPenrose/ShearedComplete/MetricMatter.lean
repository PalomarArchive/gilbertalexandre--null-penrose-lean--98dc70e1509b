module

public import NullPenrose.ShearedComplete.MetricPressure

/-!
# Admissible matter for arbitrary torsion in strictly focusing metrics

A uniform energy in the second null direction enforces strict dominant
energy. Compactness is applied to a scalar formed from the two physical
curvature contractions, which are continuous up to both cuts.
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

variable (S : ScreenMetric)

/-- Strict positivity on each closed generator. -/
def StrictFocusing : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (S.T (nVec ω.1 ω.2)), 0 < S.j ω s

def StrictDominant (W : Base → V3) (e : Base → ℝ) : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (S.T (nVec ω.1 ω.2)),
    let z := (s,nVec ω.1 ω.2)
    let J := S.Jm W ω s
    0 < S.j ω s ∧ 0 < e z ∧
      (inverse (skyBlock S.q ω s) *ᵥ J) ⬝ᵥ J < 4 * S.j ω s * e z

lemma StrictDominant.weak {S : ScreenMetric} {W : Base → V3} {e : Base → ℝ}
    (h : S.StrictDominant W e) : S.Dominant W e :=
  fun ω s hs => ⟨(h ω s hs).1.le,(h ω s hs).2.1.le,(h ω s hs).2.2.le⟩

variable (W : Base → V3) (hW : ContDiff ℝ 1 W) (h : S.StrictFocusing)
include h

lemma strict_convergence : S.NullConvergence :=
  fun ω s hs => (h ω s hs).le

lemma strict_on_tube (z : Base) (hz : z ∈ tube S.T) :
    0 < (S.coframe (S.strict_convergence h)).polar.j z := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  rw [S.polar_focus _ (θ,φ) hz.2]
  exact h _ _ hz.2

include hW in
theorem exists_strict_energy : ∃ c : ℝ, 0 < c ∧ S.StrictDominant W (fun _ => c) := by
  let P := (S.coframe (S.strict_convergence h)).polar
  let I := S.incoming (S.strict_convergence h) W (fun _ => 0) (fun _ => 0) hW
    continuous_const continuous_const
  let J := I.mixedRicci
  let f := fun z => P.hInv z (J z) ⬝ᵥ J z / P.q z
  have hJ : Continuous J := I.mixed_cont
  have hf : Continuous f :=
    ((P.hInv_C2.continuous.clm_apply hJ).dotProduct hJ).div P.q_C2.continuous
      (fun z => (P.q_pos z).ne')
  have hg : ContinuousOn (fun z => f z / (4*P.j z)) (tube S.T) :=
    hf.continuousOn.div (continuous_const.mul P.j_cont).continuousOn
      (fun z hz => (mul_pos (by norm_num) (S.strict_on_tube h z hz)).ne')
  obtain ⟨M,hM⟩ := (compact_tube S.time.continuous).exists_bound_of_continuousOn hg
  refine ⟨|M|+1,by positivity,?_⟩
  intro ω s hs
  let z := (s,nVec ω.1 ω.2)
  have hz : z ∈ tube S.T := ⟨nVec_dot_self _ _,hs⟩
  have ht : f z / (4*P.j z) < |M|+1 :=
    calc
      _ ≤ |f z / (4*P.j z)| := le_abs_self _
      _ ≤ M := hM _ hz
      _ ≤ |M| := le_abs_self _
      _ < |M|+1 := lt_add_one _
  have hi := (div_lt_iff₀ (mul_pos (by norm_num) (S.strict_on_tube h z hz))).mp ht
  have he : project (axes ω) (J z) = S.Jm W ω s :=
    S.mixed_trace (S.strict_convergence h) W _ _ hW continuous_const continuous_const ω hs
  have hp : P.j z = S.j ω s := S.polar_focus _ ω hs
  have hn : f z = (inverse (skyBlock S.q ω s) *ᵥ S.Jm W ω s) ⬝ᵥ S.Jm W ω s := by
    unfold f z
    rw [P.hInv_square ω hs,← (S.realizes (S.strict_convergence h) ω hs).1,
      Parallel.norm_sq (det_E_pos _ hs.1).ne',he]
  refine ⟨h ω s hs,by positivity,?_⟩
  rw [hn,hp,mul_comm (|M|+1)] at hi
  exact hi


include hW in
theorem strict_invariant {e p : Base → ℝ} (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))
    {ν : ℝ} (hc : S.Cross S.intrinsicGauss W e p ν) (hν : 0 ≤ ν) :
    Real.sqrt (‖SkyMomentum.dipole (S.rawMeasured W p ν)‖ ^ 2 + mν ν S.aC ^ 2) <
      SkyMomentum.energy (S.rawMeasured W p ν) := by
  apply lt_of_le_of_ne (S.invariant W e p hW he hp hd hp₀ hc hν)
  intro heq
  obtain ⟨v,t,_,hr⟩ := (S.rest_iff W e p hW he hp hd hp₀ hc hν).mp heq.symm
  have hs : (0:ℝ) ∈ Icc 0 (S.T (nVec 0 0)) := ⟨le_rfl,(S.hT _ (nVec_dot_self 0 0)).le⟩
  exact (h (0,0) _ hs).ne' (hr (0,0) _ hs).2.2.2.2.1


include hW in
theorem strict_completion (p₀ : V3 → ℝ) (hp : Continuous p₀) (hp₀ : ∀ x ∈ S2, 0 ≤ p₀ x)
    {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ c : ℝ, ∃ p : Base → ℝ, 0 < c ∧ S.StrictDominant W (fun _ => c) ∧
      Continuous p ∧ (∀ x, p (0,x) = p₀ x) ∧
      S.Cross S.intrinsicGauss W (fun _ => c) p ν ∧
      Real.sqrt (‖SkyMomentum.dipole (S.rawMeasured W p ν)‖ ^ 2 + mν ν S.aC ^ 2) <
        SkyMomentum.energy (S.rawMeasured W p ν) := by
  obtain ⟨c,hc,hd⟩ := S.exists_strict_energy W hW h
  let e : Base → ℝ := fun _ => c
  let p := S.prescribed W e p₀ ν
  have hpc : Continuous p := S.prescribed_cont W e p₀ hW continuous_const hp ν
  have hi (x : V3) : p (0,x) = p₀ x := S.prescribed_initial W e p₀ ν x
  have hh := S.prescribed_cross W e p₀ hW continuous_const ν
  refine ⟨c,p,hc,hd,hpc,hi,hh,?_⟩
  exact S.strict_invariant W hW h continuous_const hpc hd.weak
    (fun x hx => (hi x).symm ▸ hp₀ x hx) hh hν

end ScreenMetric


end

end NullPenrose.ShearedFit
