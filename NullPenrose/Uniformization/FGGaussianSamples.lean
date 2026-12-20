module

public import NullPenrose.Characteristic.CutMeasure
public import NullPenrose.Uniformization.FGGaussianMatching


/-!
# Geometric measurements along an attached AdS end

For every defining-function value close enough to the boundary, the
Gaussian chart gives its own terminal graph. This file computes the
observable in those coordinates and proves the quantitative convergence
and sharp inequality for every such choice of graphs.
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

namespace GaussianEnd


open SmoothSky
variable {A : Data} {B : A.Atlas} {z : ℝ}
  {S : Source} {O : Observer} {G : A.GeneratorFlow 5} {K : Source.Cut}

/-- One terminal cut at a positive defining-function value. -/
structure Sample (B : A.Atlas) (S : Source) (O : Observer) (G : A.GeneratorFlow 5) where
  atZ : ℝ
  good : Good B atZ
  chart : Coordinates B atZ
  surface : Source.Cut
  match_chart : Junction S O G surface atZ

namespace Sample

variable (s : Sample B S O G) (hS : S.Hypotheses A.nu)

def sky := s.match_chart.normalizedSky s.chart s.good hS

lemma admissible : (s.sky hS).normalized.Admissible A.nu :=
  s.match_chart.admissible s.chart s.good hS

def metric := (s.sky hS).normalized.S
def torsion := (s.sky hS).normalized.M.torsion
def energy := stress (s.admissible hS)
def trapped := Trace.p₀ (s.sky hS) (s.admissible hS)

/-- Direct measurement on the Gaussian cut. The parameter `τ` is the
coefficient of the quadratic normal-connection term. -/
def observable (τ : ℝ) (w : ℝ × ℝ) : ℝ :=
  let Y := s.sky hS
  let x := nVec w.1 w.2
  Y.measured A.nu w.1 w.2 + (τ-1/3) * Y.R x * (Y.Z x ⬝ᵥ Y.Z x)

lemma consistent :
    LastCut.Consistent B O (restrict G) (S.sheet A.nu) s.atZ (s.metric hS)
      (s.torsion hS) (s.energy hS) (s.trapped hS) :=
  s.match_chart.consistent s.chart s.good hS

lemma area : (s.metric hS).aC = (S.sheet A.nu).horizon :=
  (s.consistent hS).strip.horizon

lemma measured {U : Affine.Geometry} (Y : Affine.Sky U) {ν : ℝ}
    (H : Y.normalized.Admissible ν) (θ φ : ℝ) :
    Y.measured ν θ φ = Y.normalized.S.rawMeasured Y.normalized.M.torsion
      (Y.normalized.S.prescribed Y.normalized.M.torsion (stress H) (Trace.p₀ Y H) ν) ν θ φ := by
  rw [Y.measured_eq H,Y.normalized.measured_eq H.dominant.convergence]
  dsimp only [ScreenMetric.rawMeasured]
  rw [Trace.prescribed_eq Y H,← Trace.pressure_eq Y H]
  rfl

lemma observable_eq (τ : ℝ) :
    s.observable hS τ = LastCut.observable (s.metric hS) (s.torsion hS)
      ((s.metric hS).prescribed (s.torsion hS) (s.energy hS) (s.trapped hS) A.nu) A.L τ := by
  funext w
  dsimp only [observable,LastCut.observable]
  have hZ : (s.sky hS).Z (nVec w.1 w.2) =
      (s.metric hS).rawZ (s.torsion hS) (nVec w.1 w.2) :=
    (Trace.Z_eq (s.sky hS) (s.admissible hS) (nVec_dot_self _ _)).symm
  rw [measured (s.sky hS) (s.admissible hS),hZ]
  rfl

end Sample

def Attached (S : Source) (O : Observer) (G : A.GeneratorFlow 5) : Prop :=
  ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ K : Source.Cut, Nonempty (Junction S O G K z)

def Exhausts (f : ℝ → Sample B S O G) : Prop :=
  ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).atZ = z

/-- Only actual geometric cuts occur in the family. Outside a sufficiently
small collar any one of those cuts suffices. -/
theorem samples (hn : A.IsNull)
    (hc : ∀ᶠ z in 𝓝[>] (0:ℝ), Nonempty (Coordinates B z)) (ha : Attached S O G) :
    ∃ f : ℝ → Sample B S O G, Exhausts f := by
  classical
  have hh : ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ s : Sample B S O G, s.atZ = z := by
    filter_upwards [hc,ha,good hn B] with z h₁ h₂ h₃
    obtain ⟨K,⟨P⟩⟩ := h₂
    exact ⟨⟨z,h₃,h₁.some,K,P⟩,rfl⟩
  obtain ⟨_,s₀,_⟩ := hh.exists
  let f : ℝ → Sample B S O G := fun z =>
    if h : ∃ s : Sample B S O G, s.atZ = z then h.choose else s₀
  refine ⟨f,hh.mono fun z hz => ?_⟩
  rw [show f z = hz.choose from dite_eq_left hz]
  exact hz.choose_spec
/-- The measured density tends uniformly to the physical mass aspect
with the error bounded by a polynomial in the arbitrary parameter. -/
theorem estimate (hn : A.IsNull) (hS : S.Hypotheses A.nu) {f : ℝ → Sample B S O G}
    (hf : Exhausts f) :
    ∃ M ≥ 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ τ w,
      |(f z).observable hS τ w - 3*A.L/2*LastCut.aspect A w| ≤ LastCut.bound A.L M τ*z := by
  obtain ⟨M,hM,hm⟩ := LastCut.readings B hn
  refine ⟨M,hM,?_⟩
  filter_upwards [hf,hm,LastCut.StripMatch.compatible B hn,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with z hz hu hv h₀ h₁
  intro τ w
  have he := (f z).consistent hS
  rw [hz] at he
  rw [(f z).observable_eq hS]
  exact (hu (hv he.strip)).estimate A.length hM h₀ (le_of_lt h₁) τ w

/-- Every choice of compatible Gaussian truncations gives the same limits and
sharp inequality. The affine speed in the rigidity statement is fixed by
the derivative of the initial metric. -/
theorem boundary (hn : A.IsNull) (hS : S.Hypotheses A.nu) (hj : B.AlignedJets)
    (ho : AtRest A (S.sheet A.nu).horizon O)
    {f : ℝ → Sample B S O G} (hf : Exhausts f) :
    0 < (S.sheet A.nu).horizon ∧
    (∀ z, ((f z).metric hS).aC = (S.sheet A.nu).horizon) ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    (∀ τ, LastCut.atCoefficient A.L (LastCut.aspect A) (fun z => (f z).observable hS τ)) ∧
    ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu (S.sheet A.nu).horizon^2) ≤ A.boundaryEnergy ∧
    (A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu (S.sheet A.nu).horizon^2) ↔
      (S.sheet A.nu).Schwarzschild (S.sheet A.nu).horizon) := by
  have hc : ∀ᶠ z in 𝓝[>] (0:ℝ), LastCut.Consistent B O (restrict G) (S.sheet A.nu) z
      ((f z).metric hS) ((f z).torsion hS) ((f z).energy hS) ((f z).trapped hS) := by
    filter_upwards [hf] with z hz
    have hh := (f z).consistent hS
    rw [hz] at hh
    exact hh
  obtain ⟨ha,_,hi,hj',hr,h⟩ := LastCut.Consistent.boundary hn hj hc ho
  refine ⟨ha,fun z => (f z).area hS,hi,hj',fun τ => ?_,h⟩
  simp_rw [Sample.observable_eq]
  exact hr τ

end GaussianEnd

end NullPenrose.Uniformization.FG
end
