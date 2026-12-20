module

public import NullPenrose.Restart.Radial
public import NullPenrose.ShearedComplete.MaxwellCoulomb

/-!
# Reissner–Nordström rigidity for the constrained fields

For any terminal graph, equality determines the radial electric field, kills
the magnetic field and tangential radiation, and fixes both null expansions.
No constraint is placed on the free transverse Maxwell data.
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

variable {S : Physical} {H : V3 → ℝ} {A : Current} {Q ν s : ℝ}

namespace Maxwell.Field

variable (D : Field) (S : Physical)

/-- The radial charged characteristic fields in a fixed duality orientation. -/
structure ReissnerNordstrom (ν : ℝ) : Prop where
  radius : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, (S.X ω).r s = s + S.aC
  metric : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T,
    (E (S.X ω) s)ᵀ * E (S.X ω) s = (s + S.aC)^2 • (1 : M2)
  theta : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T,
    Matrix.trace (expansion (S.X ω) s) = 2 / (s + S.aC)
  pressure : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, let r := s + S.aC
    S.fitted.levelP ν s ω.1 ω.2 =
      -(1 - 2 * mCharged ν (D.Q S) S.aC / r + (D.Q S)^2 / r^2 + ν * r^2) / r
  connection : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, components S.W ω s = 0
  focus : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, (S.X ω).j s = 0
  mixed : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, components S.Jm ω s = 0
  energy : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, S.e s (sky ω) = (D.Q S / (s + S.aC)^2)^2
  radiation : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, D.t (s,sky ω) = 0
  electric : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, D.p (s,sky ω) = D.Q S / (s + S.aC)^2
  magnetic : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, D.b (s,sky ω) = 0

theorem radiation_zero (hD : D.Equations S) (r : RoundRadii S) (ω : Angle)
    (hm : s ∈ Icc 0 (S.X ω).T) : D.t (s,sky ω) = 0 := by
  have hj : normSq S (s,sky ω) (D.t (s,sky ω)) ≤ (S.X ω).j s :=
    sub_nonneg.mp (hD.dec ω s hm).1
  rw [r.j_zero ω hm.1,normSq_eq S ω hm] at hj
  have hd := (det_E_pos (S.X ω) hm.1).ne'
  rw [div_le_iff₀ (sq_pos_of_ne_zero hd),zero_mul] at hj
  have hp := Current.Coulomb.zero_of_sq_P hd hj
  exact dotProduct_self_eq_zero.mp (projection_zero (axes_frame ω) hp
    (D.tangent _ (nVec_dot_self _ _)))

theorem electric_eq (hD : D.Equations S) (r : RoundRadii S) (hν : 0 ≤ ν)
    (heq : observed S (D.H S) ν = mCharged ν (D.Q S) S.aC)
    (ω : Angle) (hm : s ∈ Icc 0 (S.X ω).T) :
    D.p (s,sky ω) = D.Q S / (s + S.aC) ^ 2 := by
  refine Current.Coulomb.extend_sphere (b := fun t => D.Q S / (t + S.aC) ^ 2)
    D.hp ?_ ?_ ω hm
  · exact continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun _ ht => pow_ne_zero _ (add_pos_of_nonneg_of_pos ht S.aC_pos).ne')
  filter_upwards [(D.coulomb S).flux_fields (D.electric S hD) r hν heq] with t ht
  filter_upwards [ht] with z hz
  intro htz
  have hh := hz.2.1
  simp only [A,sky,ite_eq_left (htz.trans_eq (S.graph z))] at hh
  exact hh


theorem rigid (hD : D.Equations S) (r : RoundRadii S) (hν : 0 ≤ ν)
    (heq : observed S (D.H S) ν = mCharged ν (D.Q S) S.aC) :
    ChargedPenrose.ae ν (D.Q S) ≤ S.aC ∧ D.ReissnerNordstrom S ν := by
  obtain ⟨ha,h⟩ := (D.coulomb S).radial (D.electric S hD) r hν heq
  refine ⟨ha,fun ω _ hs => r.radius ω hs.1,fun ω _ hs => h.metric ω hs.1,
    fun ω _ hs => h.theta ω hs.1,?_,h.connection,fun ω _ hs => r.j_zero ω hs.1,
    fun ω _ hs => h.current ω hs,h.energy,fun ω _ hs => D.radiation_zero S hD r ω hs,
    fun ω _ hs => D.electric_eq S hD r hν heq ω hs,?_⟩
  · intro ω t ht
    rw [← heq,h.observation]
    exact h.pressure_formula ν ω ht
  · intro ω t ht
    have hz := (hD.dec ω t ht).2.1
    rw [D.electric_eq S hD r hν heq ω ht,h.energy ω t ht] at hz
    nlinarith [sq_nonneg (D.b (t,sky ω))]

namespace ReissnerNordstrom

variable {D S} (h : D.ReissnerNordstrom S ν)
include h

lemma tail (ω : Angle) : D.H S (sky ω) = (D.Q S)^2 := by
  let t := (S.X ω).T
  have ht : t ∈ Icc 0 (S.X ω).T := ⟨(S.X ω).hT.le,le_rfl⟩
  have hn := add_pos_of_nonneg_of_pos ht.1 S.aC_pos
  have he : S.T (sky ω) = t := (S.graph ω).symm
  have hq : S.q (t,sky ω) = (t + S.aC)^2 := (S.q_eq ω ht).trans
    (congrArg (· ^ 2) (h.radius ω t ht))
  simp only [H,ge,gm,trace,density,he,hq,current,star,h.radiation ω t ht,h.magnetic ω t ht,
    h.electric ω t ht,map_zero,LinearMap.zero_apply,mul_zero,add_zero]
  field_simp
  simp


lemma radial (ha : ChargedPenrose.ae ν (D.Q S) ≤ S.aC) : Radial S (D.H S) (D.Q S) := by
  refine ⟨⟨?_,?_⟩,?_,h.connection,h.energy,h.tail⟩
  · intro ω
    have he := h.radius ω (S.X ω).T ⟨(S.X ω).hT.le,le_rfl⟩
    rw [(S.X ω).r_tail le_rfl] at he
    exact add_left_cancel he
  · intro ω
    simpa only [zero_add] using h.radius ω 0 ⟨le_rfl,(S.X ω).hT.le⟩
  · intro x hx
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    have he := h.pressure (θ,φ) 0 ⟨le_rfl,(S.X (θ,φ)).hT.le⟩
    simp only [zero_add,S.fitted.levelP_zero,mCharged,bStar,max_eq_left ha,phiQ] at he
    change S.fitted.p (nVec θ φ) = 0
    rw [he]
    field_simp [S.aC_pos.ne']
    ring

theorem equality (ha : ChargedPenrose.ae ν (D.Q S) ≤ S.aC) :
    observed S (D.H S) ν = mCharged ν (D.Q S) S.aC :=
  (h.radial ha).equality ha

end ReissnerNordstrom

end Maxwell.Field

end RN


end

end NullPenrose.ShearedFit
