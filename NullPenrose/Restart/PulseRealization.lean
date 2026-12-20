module

public import NullPenrose.Restart.PulseGlobal
public import NullPenrose.Restart.PulseHodge
public import NullPenrose.Restart.PulseSharpness

/-!
# Realization of the intrinsic datum by one global spacetime metric and field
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

/-- Smooth tensors on a collar of the null sheet. The last factor of
`Ambient` represents the sphere, so the tensors are restricted to its
tangent spaces by the stereographic embeddings. -/
structure Collar where
  g : Ambient → Ambient → Ambient → ℝ
  A : Ambient → Ambient → ℝ
  H : Ambient → Ambient → Ambient → ℝ
  metric : ∀ z, IsBilinearMap ℝ (g z)
  linear : ∀ z, IsLinearMap ℝ (A z)
  field : ∀ z, IsBilinearMap ℝ (H z)
  symmetric : ∀ z a b, g z a b = g z b a
  alternating : ∀ z a b, H z a b = -H z b a
  smooth : ContDiff ℝ ∞ (fun p : Ambient × Ambient × Ambient => g p.1 p.2.1 p.2.2)
  gauge : ContDiff ℝ ∞ A.uncurry
  electromagnetic : ContDiff ℝ ∞ (fun p : Ambient × Ambient × Ambient => H p.1 p.2.1 p.2.2)

namespace Fields

variable (F : Fields)

theorem global_bilinear (z : Ambient) : IsBilinearMap ℝ (F.globalMetric z) := by
  constructor <;> intros <;> simp [globalMetric,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul] <;> ring

theorem global_symmetric (z a b : Ambient) :
    F.globalMetric z a b = F.globalMetric z b a := by
  simp only [globalMetric,dotProduct_comm b.2.2 a.2.2]
  ring

theorem global_linear (z : Ambient) : IsLinearMap ℝ (F.globalPotential z) := by
  constructor <;> intros <;> simp [globalPotential] <;> ring

theorem field_bilinear (z : Ambient) : IsBilinearMap ℝ (F.globalField z) := by
  constructor <;> intros <;> simp [globalField] <;> ring

theorem global_alternating (z a b : Ambient) :
    F.globalField z a b = -F.globalField z b a := by
  simp only [globalField]
  ring

def collar : Collar where
  g := F.globalMetric
  A := F.globalPotential
  H := F.globalField
  metric := F.global_bilinear
  linear := F.global_linear
  field := F.field_bilinear
  symmetric := F.global_symmetric
  alternating := F.global_alternating
  smooth := F.metric_smooth
  gauge := F.globalPotential_smooth
  electromagnetic := F.globalField_smooth

end Fields


variable {a Q ν T : ℝ}

/-- The pullback of one collar solves the equations in the chart centered
at each generator. All characteristic measurements below refer to the
same tensor components as the Einstein and Maxwell equations. -/
structure Realizes (E : Datum a Q ν T) (C : Collar) : Prop where
  exact_field : ∀ θ φ, pullMetric θ φ C.H = exterior (pullPotential θ φ C.A)
  smooth_chart : ∀ θ φ, matrixSmooth (pullMetric θ φ C.g) ∧
      ContDiff ℝ ∞ (pullPotential θ φ C.A)
  equations : ∀ θ φ s, 0 ≤ s →
    (∀ᶠ p in 𝓝 (o s), Lorentzian (pullMetric θ φ C.g p)) ∧
      EinsteinMaxwellAt (pullMetric θ φ C.g) (pullMetric θ φ C.H) ν (o s)
  dual_closed : ∀ θ φ s, 0 ≤ s →
    ClosedAt (fun p => hodge (pullMetric θ φ C.g p) (pullMetric θ φ C.H p)) (o s)
  metric : ∀ θ φ s, pullMetric θ φ C.g (o s) = metricTable 0 (E.r (s,nVec θ φ)^2)
  affine : ∀ θ φ s k, christoffel (pullMetric θ φ C.g) (o s) k 0 0 = 0
  connection : ∀ θ φ s,
    let Γ := christoffel (pullMetric θ φ C.g) (o s)
    let W := E.W (s,nVec θ φ)
    Γ 0 2 0 = W ⬝ᵥ eθ θ φ ∧ Γ 0 3 0 = W ⬝ᵥ eφ θ φ
  trace : ∀ θ φ s,
    let Γ := christoffel (pullMetric θ φ C.g) (o s)
    (Γ 0 2 2 + Γ 0 3 3) / E.r (s,nVec θ φ)^2 = E.p (s,nVec θ φ)
  field : ∀ θ φ s,
    let H := pullMetric θ φ C.H (o s)
    let z := (s,nVec θ φ)
    H 0 1 = E.D.p z ∧ H 0 2 = E.D.t z ⬝ᵥ eθ θ φ ∧ H 0 3 = E.D.t z ⬝ᵥ eφ θ φ ∧
    H 2 3 = E.r z ^ 2 * E.D.b z
  angular : ∀ θ φ s,
    let B := pullPotential θ φ C.A (o s)
    let A := E.A (s,nVec θ φ)
    B 2 = A ⬝ᵥ eθ θ φ ∧ B 3 = A ⬝ᵥ eφ θ φ

def Realizable (E : Datum a Q ν T) : Prop := ∃ C, Realizes E C


namespace Fields

variable (F : Fields) (E : Datum a Q ν T)

/-- Joint identification of all smooth characteristic data in terms of
one zonal profile evaluated at the actual height. -/
structure Linked : Prop where
  constant : F.ν = ν
  radius : ∀ s (u : V3), E.r (s,u) = F.r (0,u 2) s
  connection : ∀ s (u : V3), E.W (s,u) = F.w (0,u 2) s • tproj u Amplitude.axis
  trace : ∀ s (u : V3), E.p (s,u) = F.p (0,u 2) s
  electric : ∀ s (u : V3), E.D.p (s,u) = F.E (0,u 2) s
  radiation : ∀ s (u : V3), E.D.t (s,u) = F.t (0,u 2) s • tproj u Amplitude.axis
  potential : ∀ s (u : V3), E.A (s,u) = F.α (0,u 2) s • tproj u Amplitude.axis

theorem potential_center (s x d : ℝ) :
    F.potential x d (o s) 2 = F.α (0,x) s * d ∧ F.potential x d (o s) 3 = 0 := by
  have hx := (valid_X s x d).value
  have hu := (valid_U s x d).value
  have hv := (valid_V s x d).value
  rw [X_v] at hx
  rw [U_v] at hu
  rw [V_v] at hv
  simp [potential,angularPotential,along,hx,hu,hv,show o s 1 = 0 from rfl,
    show o s 0 = s from rfl]

theorem realize (h : F.Linked E) (hα : dy F.α = F.t)
    (hc : ∀ x ∈ Icc (-1:ℝ) 1, ∀ s ≥ 0, F.Constraints (0,x) s) :
    Realizes E F.collar := by
  have hg := F.metric_pull
  have hf := F.field_pull
  have hp := F.potential_pull
  have hθ (θ φ : ℝ) := height_component (nVec_dot_eθ θ φ)
  have hφ (θ φ : ℝ) := height_component (nVec_dot_eφ θ φ)
  constructor
  · intro θ φ
    simp only [collar,hf,hp,F.field_exact _ _ hα]
  · intro θ φ
    simp only [collar,hg,hp]
    exact ⟨F.chart_smooth _ _,F.potential_smooth _ _⟩
  · intro θ φ s hs
    simp only [collar,hg,hf,← h.constant]
    exact ⟨F.signature _ _ _,F.equations _ _ _ (by nlinarith [sin_sq_add_cos_sq θ])
      (hc _ ⟨neg_one_le_cos _,cos_le_one _⟩ s hs)⟩
  · intro θ φ s hs
    simp only [collar,hg,hf]
    exact F.hodge_closed s _ _ (by nlinarith [sin_sq_add_cos_sq θ])
      (hc _ ⟨neg_one_le_cos _,cos_le_one _⟩ s hs)
  · intro θ φ s
    simp only [collar,hg,F.chart_at,h.radius]
    rfl
  · intro θ φ s k
    simp only [collar,hg]
    exact (F.readings _ _ _).affine k
  · intro θ φ s
    simp only [collar,hg,h.connection,smul_dotProduct,smul_eq_mul,hθ,hφ]
    have ht := (F.readings s (cos θ) (-sin θ)).connection
    simp [ht.1,ht.2,nVec,eθ,eφ,mul_comm]
  · intro θ φ s
    simp only [collar,hg,h.radius,h.trace]
    exact (F.readings _ _ _).trace
  · intro θ φ s
    simp only [collar,hf,h.electric,h.radiation,smul_dotProduct,smul_eq_mul,hθ,hφ,
      E.magnetic,mul_zero]
    have ht := (F.readings s (cos θ) (-sin θ)).electromagnetic
    simp [ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,nVec,eθ,eφ]
  · intro θ φ s
    simp only [collar,hp,h.potential,smul_dotProduct,smul_eq_mul,hθ,hφ]
    have ht := F.potential_center s (cos θ) (-sin θ)
    simp [ht.1,ht.2,nVec,eθ,eφ]

end Fields

theorem realize_pulse (C : Amplitude) (Q ν : ℝ) {δ T : ℝ} (hδ : 0 < δ) (ht : 2*δ ≤ T) :
    Realizes (C.datum Q ν hδ ht) (pulse C δ Q ν).collar := by
  refine Fields.realize _ _ ?_ (pulse_potential C δ Q ν)
    (fun _ hx _ hs => pulse_constraints C Q ν hδ hx hs)
  constructor
  · rfl
  all_goals
    intros
    simp [Amplitude.datum,pulse,rescale,Amplitude.W,Amplitude.maxwell,
      Amplitude.pressure,Amplitude.gauge,atSheet,meridianField,
      Amplitude.scaledRadiation,div_eq_mul_inv,mul_comm]

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
