module

public import NullPenrose.ShearedComplete.RadiationTrace
public import NullPenrose.ShearedComplete.RadiationContinuity

/-!
# Recovering the comparison radius, fit and charge from the tilted exterior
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


namespace Exterior

variable {θ : Voltage} {Z : Test θ} {S : Complete}

lemma Realized.delay (h : Realized S Z) (ω : Angle) :
    c θ Z.a (Z.y (sky ω)) = S.u (sky ω) + divS Z.b ω.1 ω.2 / 2 := by
  have he := congrArg plus (intercept h ω)
  rw [D3Ray.intercept,GeneralCoframeReduction.plus_ofPM,plus_sub,plus_smul,plus_one,Z.d_sq,Z.plus_H] at he
  have hi := congrArg Complex.re he
  simp at hi
  change (S.X ω).u = _ at hi
  rw [S.radius] at hi
  linarith

lemma Realized.mean_delay (h : Realized S Z) :
    (∫ ω, c θ Z.a (Z.y (sky ω)) ∂skyProb) = mean S.u := by
  have hu : HasMean (fun ω => S.u (sky ω)) (mean S.u) :=
    ⟨integrable_skyProb (S.delay.continuous.comp continuous_nVec).continuousOn,rfl⟩
  have ht : HasMean (fun ω => c θ Z.a (Z.y (sky ω))) (mean S.u) :=
    (hu.add (Z.meanDiv.scale (1/2))).congr (fun ω => by rw [h.delay]; ring) (by ring)
  exact ht.2

end Exterior


namespace Radiation

variable (A : Radiation) (S : Complete) (h : A.Regular) {θ : Voltage}
  (Z : Test θ) {Q : ℝ}

def InitialCharge (Q : ℝ) :=
  Q = ∫ ω, (S.X ω).ρ 0 * A.electric (0,sky ω) ∂skyProb

def AlignedState (ω : Angle) (s : ℝ) :=
  A.Electrovac S h Z ω s ∧ A.Aligned S h Z ω s

/-- The tilted exterior, expressed by the two explicit optical rows and
the pointwise source and connection fields. -/
structure ExteriorData : Prop where
  rows : Exterior.Realized S Z
  marginal : ∀ x ∈ S2, S.p x = 0
  state : ∀ ω s, 0 < s → A.AlignedState S h Z ω s

lemma polarized (hs : ∀ ω s, 0 < s → A.AlignedState S h Z ω s) :
    ∀ ω, Exterior.Polarized (A.beam S h Z ω) :=
  fun ω s hs' _ => (hs ω s hs').1.transverse

lemma realized_iff (hs : ∀ ω s, 0 < s → A.AlignedState S h Z ω s) :
    Exterior.Realized S Z ↔ ∀ ω, (A.beam S h Z ω).moment = 0 ∧
      (A.beam S h Z ω).MatchedJacobi :=
  Exterior.realized_iff (S := S) (Z := Z) (A.beam S h Z)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (A.polarized S h Z hs)


namespace ExteriorData

variable {A S h Z} (g : A.ExteriorData S h Z)
include g

lemma exact_ray (ω : Angle) : A.Exact S h Z ω := by
  obtain ⟨hm,hj⟩ := (A.realized_iff S h Z g.state).mp g.rows ω
  exact ⟨hm,hj,(ae_restrict_mem measurableSet_Ioi).mono (g.state ω)⟩

lemma matched : A.Matched S h Z 0 := by
  refine ⟨g.rows.mean_delay,fun ω => ?_⟩
  rw [Beam.ζ,(g.exact_ray ω).1]
  apply Complex.ext <;> simp [plus]

lemma charge (hp : ContinuousOn A.electric (Ici 0 ×ˢ S2))
    (hq : A.InitialCharge S Q) : Q = θ.val * S.area := by
  have he (ω) : A.electric (0,sky ω) = θ.val / Z.a :=
    A.initial_electric S h Z ω
      (hp.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hs => ⟨hs,nVec_dot_self _ _⟩)) (fun s hs => (g.state ω s hs).1)
  have ha : (∫ ω, (S.X ω).ρ 0 ∂skyProb) = S.area ^ 2 :=
    (Real.sq_sqrt (integral_nonneg (fun ω => ((S.X ω).ρ_pos le_rfl).le))).symm
  rw [hq]
  simp_rw [he]
  rw [integral_mul_const,ha,g.rows.horizon]
  field_simp [Z.ha.ne']


lemma equality (hl : S.Laws) (hc : S.Cancellation) (hw : A.Laws S Z Q)
    (hz : AngularZero S Z) :
    2*S.energy = (1-θ.val^2)*S.area + 2*θ.val*Q := by
  have he : (∫ ω, S.lower ω + A.gap S h Z ω ∂skyProb) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with ω
    rw [Complete.lower,g.marginal (sky ω) (nVec_dot_self _ _),mul_zero,
      A.gap_of_exact S h Z ω hw (g.exact_ray ω),zero_add]
    rfl
  rw [← sub_eq_zero,(g.matched.squares hl hc hw hz).2.2,he,g.rows.horizon]
  simp

end ExteriorData

end Radiation

end RN


end

end NullPenrose.ShearedFit
