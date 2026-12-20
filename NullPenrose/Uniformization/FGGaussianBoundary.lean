module

public import NullPenrose.Uniformization.FGGaussianSamples


/-!
# The AdS last-cut theorem for Gaussian null coordinates

The initial area radius and affine expansion are computed from the
original screen tensor. The rigidity statement refers to that tensor and
the corresponding connection and Einstein tensor on the whole half-sheet.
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

namespace Source

variable (S)

def initialSpeed (x : Sph) :=
  deriv (fun t => Rest.Geometry.radius x (S.angular (t,pt x))) 0

def initialRadius :=
  Real.sqrt (∫ x, Rest.Geometry.radius x (S.angular (0,pt x)) ^ 2 ∂skyMeasure)

/-- Intrinsic rigidity statement in the original affine coordinate.
The metric, initial outgoing normal connection, incoming expansion and
mixed Einstein component are read without normalizing the cut. -/
structure Schwarzschild (ν : ℝ) : Prop where
  expanding : ∀ x, 0 < S.initialSpeed x
  metric : ∀ x : Sph, ∀ t : ℝ, 0 ≤ t → ∀ u v : V3,
    u ⬝ᵥ pt x = 0 → v ⬝ᵥ pt x = 0 →
    S.M.g (atH (t,pt x)) (horizontal u) (horizontal v) =
      (S.initialRadius + S.initialSpeed x*t)^2 * (u ⬝ᵥ v)
  pressure : ∀ (x : Sph) (u v : Event),
    (Tetrad.standard u v).Valid S.M (atH (0,pt x)) →
    S.M.K (atH (0,pt x)) u other u + S.M.K (atH (0,pt x)) v other v = 0
  torsion : ∀ x : Sph, tproj (pt x) (S.M.torsion (0,pt x)) =
    (S.initialSpeed x)⁻¹ • tgrad (S.initialSpeed ∘ pole) (pt x)
  energy : ∀ (x : Sph) (t : ℝ), 0 ≤ t → ∀ u v : Event,
    (Tetrad.standard u v).Valid S.M (atH (t,pt x)) →
    S.M.einstein ν (atH (t,pt x)) u v ell other = 0

lemma schwarzschild_iff (ν : ℝ) :
    S.Schwarzschild ν ↔ (S.sheet ν).Schwarzschild (S.sheet ν).horizon := by
  constructor
  · intro h
    refine ⟨h.expanding,?_,?_,h.torsion,?_⟩
    · intro x t ht u v hu hv
      rw [dotProduct_comm u v]
      exact (S.angular_pair _ _ _).trans (h.metric x t ht v u hv hu)
    · intro x
      change S.trace (x,0) = 0
      obtain ⟨⟨u,v⟩,huv⟩ := S.valid (x,0)
      rw [S.trace_eq huv,point_eq (x := x) (s := 0) le_rfl]
      rw [point_eq (x := x) (s := 0) le_rfl] at huv
      exact h.pressure x u v huv
    · intro x t ht
      change S.density ν (x,t) = 0
      obtain ⟨⟨u,v⟩,huv⟩ := S.valid (x,t)
      rw [S.density_eq ν huv,point_eq (x := x) ht,Tetrad.einstein_standard]
      rw [point_eq (x := x) ht] at huv
      exact h.energy x t ht u v huv
  · intro h
    refine ⟨h.expanding,?_,?_,h.torsion,?_⟩
    · intro x t ht u v hu hv
      rw [← S.angular_pair,dotProduct_comm u v]
      exact h.metric x t ht v u hv hu
    · intro x u v huv
      rw [← point_eq (x := x) (s := 0) le_rfl] at huv ⊢
      exact (S.trace_eq huv).symm.trans (h.pressure x)
    · intro x t ht u v huv
      rw [← point_eq (x := x) ht] at huv ⊢
      rw [← Tetrad.einstein_standard]
      exact (S.density_eq ν huv).symm.trans (h.energy x t ht)

end Source

/-- The AdS last-cut theorem in two spacetime charts. All finite strips,
pressures, angular gauges and error bounds are constructed from the two
metrics, their transition maps and the null graph. Rigidity is expressed
pointwise on the original Gaussian half-sheet. -/
theorem ads_boundary (hn : A.IsNull) (hS : S.Hypotheses A.nu) :
    ∃ (G : A.GeneratorFlow 5) (O : Observer) (B : A.Atlas),
      (∀ᶠ p in collar, fderiv ℝ G.toWall p (1,A.velocity p) = 0) ∧
      AtRest A S.initialRadius O ∧ B.AlignedJets ∧
      (Attached S O G →
        0 < S.initialRadius ∧
        Integrable (LastCut.aspect A) skyProb ∧
        Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
        (∃ f : ℝ → Sample B S O G, Exhausts f ∧
          (∀ z, ((f z).metric hS).aC = S.initialRadius) ∧
          (∃ M ≥ 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ τ w,
            |(f z).observable hS τ w - 3*A.L/2*LastCut.aspect A w| ≤ LastCut.bound A.L M τ*z) ∧
          ∀ τ, LastCut.atCoefficient A.L (LastCut.aspect A) (fun z => (f z).observable hS τ)) ∧
        ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
        Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu S.initialRadius^2) ≤ A.boundaryEnergy ∧
        (A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu S.initialRadius^2) ↔
          S.Schwarzschild A.nu)) := by
  obtain ⟨B,hj,hc⟩ := SmoothSky.charts hn
  obtain ⟨G⟩ := Data.generatorFlow hn 5
  obtain ⟨O,ho⟩ := at_rest A S.initialRadius
  refine ⟨G,O,B,G.transported,ho,hj,fun ha => ?_⟩
  obtain ⟨f,hf⟩ := samples hn hc ha
  obtain ⟨h₀,hr,h₁,h₂,h₃,h₄,h₅,h₆⟩ := boundary hn hS hj ho hf
  exact ⟨h₀,h₁,h₂,⟨f,hf,hr,estimate hn hS hf,h₃⟩,h₄,h₅,
    h₆.trans (S.schwarzschild_iff A.nu).symm⟩

end GaussianEnd

end NullPenrose.Uniformization.FG
end
