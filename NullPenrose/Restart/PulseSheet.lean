module

public import NullPenrose.Restart.PulseLorentzian
public import NullPenrose.Restart.PulseExactForm
public import NullPenrose.Restart.PulseBind

/-!
# Einstein–Maxwell equations and null readings on the characteristic sheet
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Fit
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

open Component Stereo

namespace Fields

variable (F : Fields) (s x d : ℝ)

/-- The physical fields are read in an angular chart centered on the generator.
The two angular axes have unit round length. The coordinates 0 and 1 are
affine and transverse null parameters with mutual product −1. -/
structure Readings : Prop where
  metric : F.chart x d (o s) = metricTable 0 (F.area (0,x) s)
  affine : ∀ k, christoffel (F.chart x d) (o s) k 0 0 = 0
  optical :
    let Γ := christoffel (F.chart x d) (o s)
    Γ 2 0 2 = F.expansion (0,x) s ∧ Γ 3 0 3 = F.expansion (0,x) s ∧
    Γ 2 0 3 = 0 ∧ Γ 3 0 2 = 0
  connection :
    let Γ := christoffel (F.chart x d) (o s)
    Γ 0 2 0 = d * F.w (0,x) s ∧ Γ 0 3 0 = 0
  trace :
    let Γ := christoffel (F.chart x d) (o s)
    (Γ 0 2 2 + Γ 0 3 3) / F.area (0,x) s = F.p (0,x) s
  electromagnetic :
    let H := F.field x d (o s)
    H 0 1 = F.E (0,x) s ∧ H 0 2 = F.t (0,x) s * d ∧ H 0 3 = 0 ∧ H 2 3 = 0

theorem christoffel_eq : christoffel (F.chart x d) (o s) =
    (F.coefficients (0,x) s d).upper := by
  rw [← jet_gamma,F.chart_jet]
  exact Coefficients.gamma_eq _ (F.area_pos _ _).ne'

theorem readings : F.Readings s x d := by
  refine ⟨F.chart_at s x d,?_,?_,?_,?_,?_⟩
  · intro k
    rw [F.christoffel_eq]
    fin_cases k <;> rfl
  · rw [F.christoffel_eq]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [F.christoffel_eq]
    exact ⟨rfl,rfl⟩
  · simp [F.christoffel_eq,Coefficients.upper,coefficients]
    have ha := F.area_pos (0,x) s
    field_simp
    ring
  · rw [F.field_value]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem equations (hd : d^2 = 1-x^2) (h : F.Constraints (0,x) s) :
    EinsteinMaxwellAt (F.chart x d) (F.field x d) F.ν (o s) :=
  F.solved (0,x) s d hd h (F.chart_smooth x d) (F.chart_jet s x d)
    (F.field_value s x d) (F.field_first s x d)

end Fields

theorem pulse_potential (C : Amplitude) (δ Q ν : ℝ) :
    dy (pulse C δ Q ν).α = (pulse C δ Q ν).t := by
  funext p s
  have hd := (dy_spec C.vectorPotential_smooth (δ,p.2) (s/δ)).unique
    (C.potential_equation _ _)
  simp only [pulse,rescale_y C.vectorPotential_smooth,hd]
  rfl

/-- A smooth metric and one exact electromagnetic field. All ten Einstein
components and both Maxwell equations hold on the null hypersurface. -/
theorem pulse_solution (C : Amplitude) (Q ν : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x d : ℝ) (hd : d^2 = 1-x^2) :
    let F := pulse C δ Q ν
    matrixSmooth (F.chart x d) ∧ ContDiff ℝ ∞ (F.potential x d) ∧
    F.field x d = exterior (F.potential x d) ∧ (∀ p, ClosedAt (F.field x d) p) ∧
    ∀ s : ℝ, 0 ≤ s →
      (∀ᶠ p in 𝓝 (o s), Lorentzian (F.chart x d p)) ∧
      F.Readings s x d ∧ EinsteinMaxwellAt (F.chart x d) (F.field x d) ν (o s) := by
  have hx : x ∈ Icc (-1:ℝ) 1 := by constructor <;> nlinarith [sq_nonneg d]
  let F := pulse C δ Q ν
  have h := pulse_potential C δ Q ν
  exact ⟨F.chart_smooth x d,F.potential_smooth x d,F.field_exact x d h,
    F.field_closed x d h,fun s hs => ⟨F.signature s x d,F.readings s x d,
      F.equations s x d hd (pulse_constraints C Q ν hδ hx hs)⟩⟩

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
