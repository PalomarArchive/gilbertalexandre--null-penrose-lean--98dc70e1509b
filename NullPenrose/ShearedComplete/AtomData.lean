module

public import NullPenrose.ShearedComplete.AtomMatching
public import NullPenrose.ShearedComplete.AtomAngular
public import NullPenrose.ShearedComplete.D2Theorem

/-!
# Characteristic data with intersecting graphs and almost-everywhere constraints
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


namespace Atom


structure Raw where
  E : Base → Endo
  W : Base → V3
  e : Base → ℝ
  Jm : Base → V3
  n : ℕ
  T : Fin n → V3 → ℝ
  time : ∀ i, Continuous (T i)

namespace Raw

variable (R : Raw)

def cuts (x : V3) := Set.range (fun i => R.T i x)
def off (z : Base) := 0 < z.1 ∧ z.1 ∉ R.cuts z.2

variable (ω : Angle) (s : ℝ)

def M := skyBlock R.E ω s
def V := skyBlock (radial R.E) ω s
def N := skyBlock (radial (radial R.E)) ω s
def A := R.V ω s * inverse (R.M ω s)
def focus := focusing (R.M ω s) (R.N ω s)
def v := project (axes ω) (R.W (s,sky ω))
def J := project (axes ω) (R.Jm (s,sky ω))
def D := angularJet R.E ω s
def H := angularJet (radial R.E) ω s
def DA := Parallel.opticalJet (R.M ω s) (R.V ω s) (R.D ω s) (R.H ω s)
def residue (z : Base) := R.E z - z.1 • ContinuousLinearMap.id ℝ V3
def flux := L (R.D ω s) - P (R.M ω s) (R.v ω s)
def price := sq (P (R.M ω s) (R.v ω s)) / (R.M ω s).det + (R.M ω s).det * R.e (s,sky ω)

/-- The pointwise D1 requirements in the round angular frame. -/
structure Law (R : Raw) (ω : Angle) (s : ℝ) : Prop where
  parallel : R.A ω s 1 0 = R.A ω s 0 1
  convergence : 0 ≤ R.focus ω s
  energy : 0 ≤ R.e (s,sky ω)
  dominant : sq (displacement (R.M ω s) (R.J ω s)) ≤ 4 * R.focus ω s * R.e (s,sky ω)
  momentum : project (axes ω) (radial R.W (s,sky ω)) =
    rhs (R.M ω s) (R.A ω s) (R.D ω s) (R.DA ω s) (R.v ω s) (R.J ω s)

/-- Unrestricted angles carry ordinary Lebesgue measure. The coordinate
singularities are null and no constraints are imposed on the graphs. -/
def AlmostEverywhere : Prop :=
  ∀ᵐ z : Angle × ℝ ∂MeasureTheory.volume, R.off (z.2,sky z.1) → R.Law z.1 z.2


lemma finite (x : V3) : (R.cuts x).Finite := finite_range _

lemma off_open : IsOpen {z : Base | R.off z} := by
  have he : {z : Base | R.off z} =
      {z : Base | 0 < z.1} ∩ ⋂ i, {z : Base | R.T i z.2 ≠ z.1} := by
    ext z
    simp [off,cuts]
  rw [he]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_iInter_of_finite fun i => isOpen_ne_fun
      ((R.time i).comp continuous_snd) continuous_fst)

lemma past : ∀ᶠ s in atTop, ∀ x ∈ S2, R.off (s,x) := by
  have hg : ∀ᶠ s in atTop, ∀ i, ∀ x ∈ S2, R.T i x < s := by
    rw [eventually_all]
    intro i
    obtain ⟨B,hB⟩ := isCompact_S2.exists_bound_of_continuousOn (R.time i).continuousOn
    filter_upwards [eventually_gt_atTop B] with t ht x hx
    exact ((Real.le_norm_self _).trans (hB x hx)).trans_lt ht
  filter_upwards [hg,eventually_gt_atTop (0:ℝ)] with t ht hp x hx
  exact ⟨hp,fun ⟨i,he⟩ => (ht i x hx).ne he⟩

end Raw


/-- Atom-free data. The optical shape and mixed derivatives are computed
from E, and no transmission relation for a differentiated flux is assumed. -/
structure Sheet extends Raw where
  frame : ∀ z, First E z
  torsion : ContinuousOn W (Ici 0 ×ˢ S2)
  regular : ∀ z : Base, z.2 ∈ S2 → toRaw.off z →
    ContDiffAt ℝ 3 E z ∧ ContDiffAt ℝ 1 W z ∧ ContDiffAt ℝ 0 e z ∧ ContDiffAt ℝ 0 Jm z
  orientation : ∀ ω s, 0 ≤ s → 0 < (toRaw.M ω s).det
  ae : toRaw.AlmostEverywhere
  p : V3 → ℝ
  pressure : Continuous p
  G : V3 → Endo
  smooth : ContDiff ℝ 2 G
  intercept : ∀ ω i j, Tendsto (fun s => (toRaw.M ω s - s • (1:M2)) i j) atTop
    (𝓝 (block (axes ω) (G (sky ω)) i j))
  derivative : ∀ ω i j, Tendsto (fun s => s * (toRaw.V ω s - (1:M2)) i j) atTop (𝓝 0)
  angular : ∃ C : ℝ, ∀ᶠ s in atTop, ∀ x ∈ S2, JetBound (fun y => toRaw.residue (s,y)) x C
  decay : ∃ C : ℝ, ∀ᶠ s in atTop, ∀ x ∈ S2, ‖W (s,x)‖ ≤ C/s
  matter : ∃ m : ℝ → ℝ, IntegrableOn m (Ioi 0) ∧
    ∀ s > 0, ∀ ω, toRaw.off (s,sky ω) → (toRaw.M ω s).det * e (s,sky ω) ≤ m s

namespace Sheet

variable (S : Sheet)

def u (x : V3) := Screen.tr x (S.G x) / 2

lemma delay : ContDiff ℝ 2 S.u :=
  (Screen.tr_smooth contDiff_id S.smooth).div_const _

lemma frame_C1 : ContDiff ℝ 1 S.E := contDiff_iff_contDiffAt.mpr fun z => (S.frame z).smooth

end Sheet

end Atom

end RN


end

end NullPenrose.ShearedFit
