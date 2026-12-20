module

public import NullPenrose.Uniformization.FGMaxwellIntrinsic
public import NullPenrose.Uniformization.FGAdSAffineSpeed

/-!
# Charged AdS inequality and equality

The comparison uses the actual pair of Maxwell two-forms, closure and duality,
the directional residual condition, and smooth compactified fields at the end.
The conclusion constructs a speed from the Gaussian cut metric. Only the rigidity
clause uses the optimizing observer. Its condition is expressed by tensor readings
in the original affine chart, with no null transport variables among the inputs.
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
variable {A : Data} {B : A.Atlas} {S : Source} {O : Observer}
    {W U : TwoForm} {P : ℝ → Cyl → Event} {q : Base → Endo} {c : V3 → ℝ}

def RadialRN (M : Raw) (ν a Q : ℝ) (c : V3 → ℝ) : Prop :=
  ∀ x ∈ S2, 0 < c x ∧
    (∀ b, b ⬝ᵥ x = 0 → M.d (atH (0,x)) other ell (horizontal b)/2 =
      fderiv ℝ c x b / c x) ∧
    ∀ s ≥ 0, let y := atH (s,x)
      (∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
        M.g y (horizontal u) (horizontal v) = (a+c x*s)^2*(u ⬝ᵥ v)) ∧
      ∀ i j, (Tetrad.standard i j).Valid M y →
        M.einstein ν y i j ell other = Q^2/(a+c x*s)^4 ∧
          (s = 0 → M.K y i other i + M.K y j other j = 0)

theorem radial_iff {ν Q : ℝ} (hq : Metric S q) (hc : ContDiff ℝ 1 c) (he : Speed q c) :
    RNGeometry (S.sheet ν) (S.sheet ν).horizon Q ↔ RadialRN S.M ν (areaRadius q) Q c := by
  rw [hq.area.2]
  constructor
  · intro hs x hx
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    let y := skyPt (θ,φ)
    change 0 < c (pt y) ∧ _
    refine ⟨(hq.speed he y).symm ▸ hs.expanding y, (hq.torsion_iff hc he y).mp
      (hs.torsion y),?_⟩
    intro s hs'
    change (∀ u v : V3, u ⬝ᵥ pt y = 0 → v ⬝ᵥ pt y = 0 → _) ∧ _
    constructor
    · intro u v hu hv
      have hv' := hs.metric y s hs' v u hv hu
      change S.angular (s,pt y) v ⬝ᵥ u =
        (S.initialRadius+S.initialSpeed y*s)^2 * (v ⬝ᵥ u) at hv'
      rw [S.angular_pair,← hq.speed he y,dotProduct_comm v u] at hv'
      exact hv'
    · intro i j ht
      change (Tetrad.standard i j).Valid S.M (atH (s,pt y)) at ht
      refine ⟨?_,fun hz => ?_⟩
      · have hv := hs.energy y s hs'
        change S.density ν (y,s) = Q^2/(S.initialRadius+S.initialSpeed y*s)^4 at hv
        rw [← Source.point_eq (x := y) hs'] at ht
        rw [S.density_eq ν ht,Source.point_eq hs',Tetrad.einstein_standard,← hq.speed he] at hv
        exact hv
      · subst s
        have hv : S.trace (y,0) = 0 := hs.pressure y
        rw [← Source.point_eq (x := y) (s := 0) le_rfl] at ht
        rw [S.trace_eq ht,Source.point_eq (s := 0) le_rfl] at hv
        exact hv
  · intro H
    have hp (x : Sph) := H (pt x) (pt_dot_self x)
    refine ⟨fun x => ?_,?_,?_,fun x => (hq.torsion_iff hc he x).mpr (hp x).2.1,?_⟩
    · change 0 < S.initialSpeed x
      exact (hq.speed he x) ▸ (hp x).1
    · intro x s hs u v hu hv
      change S.angular (s,pt x) u ⬝ᵥ v =
        (S.initialRadius+S.initialSpeed x*s)^2 * (u ⬝ᵥ v)
      rw [S.angular_pair,← hq.speed he,dotProduct_comm u v]
      exact ((hp x).2.2 s hs).1 v u hv hu
    · intro x
      obtain ⟨⟨u,v⟩,ht⟩ := S.valid (x,0)
      change S.trace (x,0) = 0
      rw [S.trace_eq ht,Source.point_eq (s := 0) le_rfl]
      rw [Source.point_eq (s := 0) le_rfl] at ht
      exact (((hp x).2.2 0 le_rfl).2 u v ht).2 rfl
    · intro x s hs
      obtain ⟨⟨u,v⟩,ht⟩ := S.valid (x,s)
      change S.density ν (x,s) = Q^2/(S.initialRadius+S.initialSpeed x*s)^4
      rw [S.density_eq ν ht,Source.point_eq hs,Tetrad.einstein_standard,← hq.speed he]
      rw [Source.point_eq hs] at ht
      exact (((hp x).2.2 s hs).2 u v ht).1

theorem charged_boundary {F k : Base → V3} {T : ℝ → V3 → ℝ}
    (m : Matter S W U A.nu) (D : Compactification A W P) (E : Compactification A U P)
    (hq : Metric S q) (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let Q := initialCharge S.M W
    let d := LastCut.chargeD A.L (LastCut.aspect A)
    let e := LastCut.chargeE A.L (LastCut.aspect A)
    let a := areaRadius q
    Integrable (fun w => Real.sqrt (level q w 0)) skyProb ∧ 0 < a ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    ‖d‖ < e ∧ Real.sqrt (‖d‖^2 + mCharged A.nu Q a^2) ≤ e ∧
    (∃ c : V3 → ℝ, ContDiff ℝ 5 c ∧ Speed q c ∧
      (inner ℝ (WithLp.toLp 2 O.v : Fit.E3) d = -‖d‖ →
      Real.sinh O.t = ‖d‖ / mCharged A.nu Q a →
      (e = Real.sqrt (‖d‖^2 + mCharged A.nu Q a^2) ↔
        ChargedPenrose.ae A.nu Q ≤ a ∧ RadialRN S.M A.nu a Q c))) ∧
    Limit A S.M P ∧
    ∃ (B : A.Atlas) (G : A.GeneratorFlow 5) (f : ℝ → Sample B S O G), Exhausts f ∧
      ∀ τ, LastCut.atCoefficient A.L (LastCut.aspect A)
        (fun z => observable W U (f z) m.full τ) := by
  have hn := hj.isNull
  obtain ⟨G⟩ := Data.generatorFlow hn 5
  obtain ⟨B,hal,hB⟩ := SmoothSky.charts hn
  obtain ⟨f,hf,hp⟩ := hj.samples hF hw G hB
  obtain ⟨ha,hi,hv,hl,ht,_⟩ := GaussianEnd.comparison hn m.full hf
  obtain ⟨c,hc,he⟩ := hq.exists_speed
  dsimp only
  rw [LastCut.energy,LastCut.dipole,hq.area.2]
  refine ⟨hq.area.1,ha,hi,hv,ht,bound m hn D E hf hp,⟨c,hc,he,?_⟩,full_limit hn m.full hf hp hl,
    B,G,f,hf,charge_limit hn D E m.full hf hp⟩
  intro hd hr
  obtain ⟨R,L,⟨H⟩,hL⟩ := exhaustion m hn D E hf hp
  have hh := radial_iff (ν := A.nu) (Q := initialCharge S.M W) hq (hc.of_le (by norm_num)) he
  rw [hq.area.2] at hh
  exact (equality_iff H hal ha rfl ⟨hd,hr⟩ L hL).trans (and_congr_right' hh)

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
