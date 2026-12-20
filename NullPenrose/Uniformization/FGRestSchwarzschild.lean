module

public import NullPenrose.Characteristic.MaxwellOptimal
public import NullPenrose.Characteristic.CutRadial
public import NullPenrose.Uniformization.FGRestAllFields

/-!
# Full uncharged AdS rigidity

Setting both Maxwell forms to zero converts the finite Coulomb criterion into
the Schwarzschild fields on every positive smooth graph. The original wall
observer can be arbitrary.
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

variable {A : Data} {S : Source} {O V : Observer} {ν : ℝ}

lemma neutralMatter (m : S.Hypotheses ν) : Matter S zeroField zeroField ν := by
  refine ⟨m.trapped,fun _ _ _ => zeroField_closed _,fun _ _ _ => zeroField_closed _,?_,?_⟩
  · intro z hx hs
    obtain ⟨u,v,ht,_⟩ := m.dominant z hx hs
    refine ⟨_,ht,fun a b _ _ => ?_⟩
    rw [zeroField.minors a b ht ht]
    simp [zeroField]
  · intro z hx hs
    obtain ⟨u,v,ht,hp⟩ := m.dominant z hx hs
    refine ⟨u,v,ht,fun a ha hl hn hc => ?_⟩
    rw [TwoForm.residual,Tetrad.einstein_standard]
    simpa [TwoForm.stress,TwoForm.product,Tetrad.trace,Tetrad.contract,zeroField]
      using hp a ha hl hn hc

def neutralCompact (A : Data) (P : ℝ → Cyl → Event) : Compactification A zeroField P where
  F _ := 0
  smooth _ := contDiffAt_const
  match_cut := Eventually.of_forall fun _ _ _ _ _ _ => rfl

lemma uncharged {a : ℝ} (ha : 0 < a) :
    mCharged ν 0 a = mν ν a ∧ ChargedPenrose.ae ν 0 ≤ a := by
  simp [mCharged,phiQ,bStar,ChargedPenrose.ae,mν,ha.le]

lemma zero_radial (A : Segment) (Y : Affine.Sky A.geometry)
    (H : A.geometry.EnergyCondition ν) (hν : 0 ≤ ν) :
    Y.normalized.Coulomb (zeroField.pull Y.input.map) ν ↔ Y.normalized.Radial ν := by
  have hr := A.charged_fixed Y (zeroField_source _) (zeroField_residual H) hν
  have hz : Y.charged zeroField zeroField ν = Y.aspect (1/3) ν := by
    funext θ φ
    simp [Affine.Sky.charged,Affine.Sky.normalField,zeroField]
  have hp : 0 < A.geometry.aC := Y.area ▸ Y.normalized.S.aC_pos
  rw [hz,zeroField_charge,(uncharged hp).1,and_iff_right (uncharged hp).2,
    A.aspect_normalized Y H,← Y.area] at hr
  exact hr.symm.trans ((A.admissible H Y).fixed hν)


/-- The uncharged rest-frame fields on every terminal graph of the
given Gaussian coordinates. -/
def SchwarzschildSheet (m : S.Hypotheses ν) (O V : Observer) : Prop :=
  ∀ K : Source.Cut, ∃ (he : FinallyExpanding S.M K.T)
    (Y : Affine.Sky (Source.segment m K he).geometry),
    Y.φ = (skyChange O V).F ∧ Y.normalized.Radial ν

lemma schwarzschild_iff (m : S.Hypotheses ν) (hν : 0 ≤ ν) :
    Slices.Complete (neutralMatter m) O V ↔ SchwarzschildSheet m O V := by
  constructor
  · intro h K
    obtain ⟨D,hD⟩ := h K
    exact ⟨D.expands,D.Y,D.labels,(zero_radial (Source.segment m K D.expands) D.Y
      (Source.energy m K D.expands) hν).mp hD⟩
  · intro h K
    obtain ⟨he,Y,hY,hr⟩ := h K
    exact ⟨⟨he,Y,hY⟩,(zero_radial (Source.segment m K he) Y
      (Source.energy m K he) hν).mpr hr⟩

/-- Uncharged boundary inequality and complete equality characterization.
The attachment to the optimizing sky and every finite normalized chart
are constructed from the original coordinates. -/
theorem schwarzschild_boundary {F k : Base → V3} {T : ℝ → V3 → ℝ}
    {P : ℝ → Cyl → Event} (m : S.Hypotheses A.nu)
    (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let a := (S.sheet A.nu).horizon
    0 < a ∧ ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ≤ A.boundaryEnergy ∧
    Limit A S.M P ∧ ∃ V, AtRest A a V ∧
      (A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ↔
        SchwarzschildSheet m O V) := by
  have hq : AffineChart.Metric S S.angular := fun s x u v => S.angular_pair (s,x) v u
  let C := neutralCompact A P
  obtain ⟨_,ha,_,_,ht,hb,_,hl,_⟩ := charged_boundary (neutralMatter m) C C hq hF hw hj
  rw [hq.area.2] at ha
  rw [LastCut.dipole,LastCut.energy] at ht
  rw [zeroField_charge,hq.area.2,(uncharged ha).1,LastCut.dipole,LastCut.energy] at hb
  obtain ⟨V,hv,hr⟩ := rest_boundary (neutralMatter m) C C hF hw hj
  have he := (Slices.complete_iff (O := O) (V := V) (neutralMatter m) ha).trans
    (schwarzschild_iff m A.nu_pos.le)
  change 0 < (S.sheet A.nu).horizon at ha
  rw [zeroField_charge] at hv hr he
  have ht' := hv.rapidity
  rw [(uncharged ha).1] at ht'
  rw [(uncharged ha).1,and_iff_right (uncharged ha).2] at hr
  exact ⟨ha,ht,hb,hl,V,⟨hv.axis,ht'⟩,hr.trans he⟩

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
