module

public import NullPenrose.ShearedComplete.MaxwellInvariant
public import NullPenrose.ShearedComplete.RestObserver

/-!
# Equality before and after electric–magnetic duality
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



namespace RN.Maxwell

open Gauge NullPenrose.ChargedPenrose

namespace Field

variable (D : Field) (S : Physical)

/-- All the constrained fields in the center of momentum frame. The two
fluxes are kept separate, including the zero total charge case. -/
structure Dyonic : Prop where
  saturation : S.Saturated
  delay : ∀ x ∈ S2, S.u x = S.aC
  pressure : ∀ x ∈ S2, S.p x = 0
  connection : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), tproj x (S.W s x) = 0
  energy : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), S.e s x = (D.totalCharge S / (s + S.aC)^2)^2
  radiation : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), D.t (s,x) = 0
  electric : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), D.p (s,x) = D.Q S / (s + S.aC)^2
  magnetic : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), D.b (s,x) = D.magneticCharge S / (s + S.aC)^2

variable {D S} {ν : ℝ}

theorem Dyonic.round (h : D.Dyonic S) : RoundRadii S := by
  have hd (ω : Angle) : (S.X ω).u = S.aC :=
    (S.radius ω).trans (h.delay _ (nVec_dot_self _ _))
  exact ⟨hd,fun ω => (h.saturation.initial ω).trans (hd ω)⟩

theorem Dyonic.radial (h : D.Dyonic S) : RN.Radial S (D.H S) (D.totalCharge S) := by
  refine ⟨h.round,h.pressure,?_,?_,?_⟩
  · intro ω s ht
    rw [S.graph] at ht
    change project (axes ω) (S.W s (nVec ω.1 ω.2)) = 0
    rw [← project_tangent (axes_frame ω),h.connection _ (nVec_dot_self _ _) s ht]
    ext i
    simp [project]
  · intro ω s ht
    rw [S.graph] at ht
    exact h.energy _ (nVec_dot_self _ _) _ ht
  intro ω
  let t := (S.X ω).T
  have ht : t ∈ Icc 0 (S.X ω).T := ⟨(S.X ω).hT.le,le_rfl⟩
  have hn := add_pos_of_nonneg_of_pos ht.1 S.aC_pos
  have he : S.T (sky ω) = t := (S.graph ω).symm
  have hq : S.q (t,sky ω) = (t + S.aC)^2 := (S.q_eq ω ht).trans
    (congrArg (· ^ 2) (h.round.radius ω ht.1))
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  have hm : t ∈ Icc 0 (S.T (sky ω)) := by rw [he]; exact ht
  simp only [H,ge,gm,trace,density,he,hq,current,star,h.radiation _ hx t hm,
    h.magnetic _ hx t hm,h.electric _ hx t hm,map_zero,LinearMap.zero_apply,add_zero,
    totalCharge,Real.sq_sqrt (show 0 ≤ D.Q S ^ 2 + D.magneticCharge S ^ 2 by positivity)]
  field_simp

private lemma undo_duality {a b X Y p q u : ℝ} (hab : a^2+b^2 = 1)
    (he : a * X + b * Y = (a * p + b * q) / u)
    (hm : a * Y - b * X = 0) (hf : a * q - b * p = 0) :
    X = p / u ∧ Y = q / u := by
  simp only [div_eq_mul_inv] at *
  constructor
  · linear_combination a * he - b * hm + b * u⁻¹ * hf - (X - p * u⁻¹) * hab
  · linear_combination b * he + a * hm - a * u⁻¹ * hf - (Y - q * u⁻¹) * hab

lemma dyonic_of_eq (hD : D.Equations S) (hν : 0 ≤ ν)
    (hh : cost S D ν = threshold S D ν) :
    ChargedPenrose.ae ν (D.totalCharge S) ≤ S.aC ∧ D.Dyonic S := by
  obtain ⟨F,hF,hQ,hM,hH,a,b,hab,hr⟩ := D.orient S hD
  have he : observed S (F.H S) ν = mCharged ν (F.Q S) S.aC := by
    unfold observed
    simp_rw [hQ,hH]
    exact hh
  obtain ⟨ha,h⟩ := (F.equality_iff S hF ((D.total_nonneg S).trans hQ.ge) hν
    (fun _ ht Z => F.laws S Z hF ht)).mp he
  have r := h.radial ha
  obtain ⟨hs,hd,hp,hw,-⟩ := r.vacuum.radial_on_sphere.mp r.vacuum_radial
  have hpair (x : V3) (hx : x ∈ S2) (s : ℝ) (hm : s ∈ Icc 0 (S.T x)) :
      D.p (s,x) = D.Q S / (s + S.aC)^2 ∧ D.b (s,x) = D.magneticCharge S / (s + S.aC)^2 := by
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    have ht : s ∈ Icc 0 (S.X (θ,φ)).T := by rw [S.graph]; exact hm
    have h1 := h.electric (θ,φ) s ht
    have h2 := h.magnetic (θ,φ) s ht
    rw [hr,rotate_charge] at h1
    rw [hr] at h2
    rw [hr,rotate_magnetic] at hM
    exact undo_duality hab h1 h2 hM
  rw [← hQ]
  refine ⟨ha,hs,hd,hp,hw,?_,?_,fun x hx s hm => (hpair x hx s hm).1,
    fun x hx s hm => (hpair x hx s hm).2⟩
  · intro x hx s hm
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    rw [← hQ]
    exact h.energy (θ,φ) s (by rw [S.graph]; exact hm)
  · intro x hx s hm
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    exact D.radiation_zero S hD r.toRoundRadii (θ,φ) (by rw [S.graph]; exact hm)

theorem dyonic_iff (hD : D.Equations S) (hν : 0 ≤ ν) :
    cost S D ν = threshold S D ν ↔ ChargedPenrose.ae ν (D.totalCharge S) ≤ S.aC ∧
      D.Dyonic S :=
  ⟨dyonic_of_eq hD hν,fun ⟨ha,h⟩ => h.radial.equality ha⟩

end Field

end RN.Maxwell

end

end NullPenrose.ShearedFit
