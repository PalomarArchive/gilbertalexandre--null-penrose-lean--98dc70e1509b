module

public import NullPenrose.Uniformization.FGRestRecovery

/-!
# AdS rigidity of all constrained charged fields

The same rest observer, duality rotation and affine speed apply across
all positive smooth terminal graphs. In every normalized chart the
metric, optical tensor, torsion, pressure, Maxwell traces and null
Einstein contractions satisfy the Reissner–Nordström formulas.
These fields characterize equality, including the extremal case.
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


namespace BoundaryMaxwell

open EM NullPenrose.ChargedPenrose AffineChart

open NullPenrose.ChargedPenrose

namespace Slices

variable {S : Source} {O V : Observer} {ν : ℝ} {W U : TwoForm}
  {m : Matter S W U ν} {K : Source.Cut}


/-- One duality rotation for all cuts, with the identity rotation
when both fluxes vanish. -/
structure Duality (e b Q : ℝ) where
  α : ℝ
  β : ℝ
  unit : α^2 + β^2 = 1
  electric : α*e + β*b = Q
  magnetic : α*b - β*e = 0

theorem rotation (M : Raw) (W : TwoForm) :
    Nonempty (Duality (electricFlux M W) (magneticFlux W) (initialCharge M W)) := by
  let Q := initialCharge M W
  let e := electricFlux M W
  let b := magneticFlux W
  have hn : Q^2 = e^2+b^2 := Real.sq_sqrt (by positivity)
  by_cases hq : Q = 0
  · have he : e = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg b])
    have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg e])
    change Nonempty (Duality e b Q)
    rw [hq,he,hb]
    exact ⟨⟨1,0,by norm_num,by ring,by ring⟩⟩
  · refine ⟨⟨e/Q,b/Q,?_,?_,?_⟩⟩
    · rw [div_pow,div_pow,← add_div,← hn,div_self (pow_ne_zero _ hq)]
    · change e/Q*e + b/Q*b = Q
      field_simp
      linear_combination -hn
    · change e/Q*b - b/Q*e = 0
      ring


abbrev Phase (S : Source) (W : TwoForm) :=
  Duality (electricFlux S.M W) (magneticFlux W) (initialCharge S.M W)

/-- All the constrained fields of a normalized Gaussian chart. The
centre map records the original event represented by every normalized
point. The Maxwell phase and the rate of the clock are common to all
finite observing cuts. -/
structure RadialFields (D : Level m O V K) (p : Phase S W) : Prop where
  positive : ∀ x, 0 < slope S O V ν x
  length : ∀ x : Sph, D.Y.normalized.S.T (pt x) =
    K.T (pt ((skyChange O V).φ x)) * slope S O V ν x
  clock : ∀ x : Sph, ∀ s ∈ Icc 0 (D.Y.normalized.S.T (pt x)),
    D.Y.input.center (s,pt x) =
      atH (s / slope S O V ν x,pt ((skyChange O V).φ x))
  coulomb : D.Y.normalized.Coulomb (W.pull D.Y.input.map) ν
  stress : ∀ z ∈ tube D.Y.normalized.S.T, ∀ T : Tetrad,
    T.Valid D.Y.normalized.M (atH z) → ∀ l, Tan z.2 l →
      (W.pull D.Y.input.map).residual D.Y.normalized.M T ν (atH z) ell l = 0
  levels : ∀ w, ∀ s ∈ Icc 0 (D.Y.normalized.S.T (nVec w.1 w.2)),
    let z := (s,nVec w.1 w.2)
    let r := s+(S.sheet ν).horizon
    let Q := initialCharge S.M W
    let F := D.Y.field W
    D.Y.normalized.expansion z (axes w 0) (axes w 1) =
      -(1/r)*(1-2*mCharged ν Q (S.sheet ν).horizon/r+Q^2/r^2+ν*r^2) ∧
    p.α*F.p z + p.β*F.b z = Q/r^2 ∧ p.α*F.b z - p.β*F.p z = 0

theorem radial_fields
    (h : RNGeometry (reframe (S.sheet ν) O V) (S.sheet ν).horizon (initialCharge S.M W))
    (ha : 0 < (S.sheet ν).horizon)
    (he : ChargedPenrose.ae ν (initialCharge S.M W) ≤ (S.sheet ν).horizon)
    (D : Level m O V K) (p : Phase S W) : RadialFields D p := by
  have hc := coulomb h ha D rfl rfl
  refine ⟨h.expanding,?_,?_,hc,fun _ hz _ ht _ hl => hc.residual hz ht hl,?_⟩
  · intro x
    exact (duration D x).trans
      (congrArg (K.T (pt ((skyChange O V).φ x)) * ·) (dilation_eq h ha D x))
  · intro x s hs
    rw [Input.center,Input.oldBase,Source.source_time (S := S) (I := D.Y.input) rfl hs,
      dilation_eq h ha D]
    exact congrArg (fun y => atH (s / slope S O V ν x,y))
      ((congrFun D.labels _).trans ((skyChange O V).f_eq x))
  · intro w s hs
    dsimp only
    have hs' := he
    rw [← sky_area D,← sky_charge D] at hs'
    have hp := hc.pressure hs' w hs
    dsimp only at hp
    rw [sky_area D,sky_charge D] at hp
    refine ⟨hp,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,hf,hb⟩ := hc w s hs
    let z := (s,nVec w.1 w.2)
    change (D.Y.field W).p z = D.Y.normalized.S.fluxMean (D.Y.field W).p /
      (s+D.Y.normalized.S.aC)^2 at hf
    change (D.Y.field W).b z = D.Y.normalized.S.fluxMean (D.Y.field W).b /
      (s+D.Y.normalized.S.aC)^2 at hb
    rw [D.Y.electric_mean,sky_area D] at hf
    rw [magnetic D,sky_area D] at hb
    dsimp only [z] at hf hb
    rw [hf,hb,← mul_div_assoc,← mul_div_assoc,← add_div,
      ← mul_div_assoc,← mul_div_assoc,← sub_div]
    change (_ * electricFlux S.M W + _ * magneticFlux W) / _ = _ ∧
      (_ * magneticFlux W - _ * electricFlux S.M W) / _ = _
    rw [p.electric,p.magnetic,zero_div]
    exact ⟨rfl,rfl⟩


def ReissnerNordstrom (m : Matter S W U ν) (O V : Observer) : Prop :=
  ∃ p : Phase S W, ∀ K : Source.Cut, ∃ D : Level m O V K, RadialFields D p

theorem full_iff (m : Matter S W U ν) (ha : 0 < (S.sheet ν).horizon)
    (he : ChargedPenrose.ae ν (initialCharge S.M W) ≤ (S.sheet ν).horizon) :
    RNGeometry (reframe (S.sheet ν) O V) (S.sheet ν).horizon (initialCharge S.M W) ↔
      ReissnerNordstrom m O V := by
  constructor
  · intro h
    obtain ⟨p⟩ := rotation S.M W
    exact ⟨p,fun K => ⟨level m h ha K,radial_fields h ha he _ p⟩⟩
  · rintro ⟨p,h⟩
    apply (complete_iff m ha).mpr
    intro K
    obtain ⟨D,hD⟩ := h K
    exact ⟨D,hD.coulomb⟩

end Slices

variable {A : Data} {S : Source} {O : Observer} {W U : TwoForm}
    {P : ℝ → Cyl → Event}

/-- Charged AdS equality in the actual rest frame. Every smooth
positive terminal graph in the supplied affine coordinates has the
full radial fields, with one charge rotation and one affine speed
per generator. Conversely the full fields force equality. -/
theorem full_boundary {F k : Base → V3} {T : ℝ → V3 → ℝ}
    (m : Matter S W U A.nu) (D : Compactification A W P) (E : Compactification A U P)
    (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let a := (S.sheet A.nu).horizon
    let Q := initialCharge S.M W
    0 < a ∧ ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 + mCharged A.nu Q a^2) ≤ A.boundaryEnergy ∧
    ChargedLimit A S.M W U P ∧
    ∃ V, RestObserver A a Q V ∧
      (A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mCharged A.nu Q a^2) ↔
        ChargedPenrose.ae A.nu Q ≤ a ∧ Slices.ReissnerNordstrom m O V) := by
  have hq : AffineChart.Metric S S.angular := fun s x u v => S.angular_pair (s,x) v u
  obtain ⟨_,ha,_,_,ht,hb,_,hl⟩ := observed_iff m D E hq hF hw hj
  rw [hq.area.2] at ha
  rw [LastCut.dipole,LastCut.energy] at ht
  rw [measuredCharge_eq hq,hq.area.2,LastCut.dipole,LastCut.energy] at hb
  obtain ⟨V,hv,hr⟩ := rest_boundary m D E hF hw hj
  exact ⟨ha,ht,hb,hl,V,hv,hr.trans (and_congr_right (Slices.full_iff m ha))⟩

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
