module

public import NullPenrose.Characteristic.MaxwellFinite
public import NullPenrose.Uniformization.FGMaxwellReadings


/-!
# Charged AdS comparison for an affine chart

Maxwell's two equations and the residual energy condition descend to
every finite normalized sky. Its Gaussian charge is the flux through
the common initial cut. The boundary mass bound follows by passing
to the limit of these actual charged observations.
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

open EM
variable {A : Data} {B : A.Atlas} {S : Source} {O : Observer}
  {G : A.GeneratorFlow 5} {W U : TwoForm} {P : ℝ → Cyl → Event}

open NullPenrose.ChargedPenrose

/-- The source equations and the one-direction energy condition for
the residual tensor are imposed in a single affine chart. -/
structure Matter (S : Source) (W U : TwoForm) (ν : ℝ) : Prop where
  trapped : InitiallyTrapped S.M
  faraday : ∀ z : Base, z.2 ∈ S2 → 0 ≤ z.1 → W.ClosedAt (atH z)
  gauss : ∀ z : Base, z.2 ∈ S2 → 0 ≤ z.1 → U.ClosedAt (atH z)
  dual : ∀ z : Base, z.2 ∈ S2 → 0 ≤ z.1 → W.DualAt U S.M (atH z)
  energy : ∀ z : Base, z.2 ∈ S2 → 0 ≤ z.1 →
    ∃ u v : Event, (Tetrad.standard u v).Valid S.M (atH z) ∧
      ∀ a : Event, Tan z.2 a → 0 ≤ a.1 → 0 ≤ a.2.1 → S.M.g (atH z) a a ≤ 0 →
        0 ≤ W.residual S.M (Tetrad.standard u v) ν (atH z) ell a

namespace Matter

variable {ν : ℝ} (h : Matter S W U ν)

include h

lemma full : S.Hypotheses ν := by
  refine ⟨h.trapped,fun z hx ht => ?_⟩
  obtain ⟨u,v,hv,hp⟩ := h.energy z hx ht
  refine ⟨u,v,hv,fun a ha hl hn hq => ?_⟩
  have hb := S.split z hx ht
  have hf : Future (Tetrad.standard u v) S.M (atH z) a :=
    ⟨ha,(hb.hl a).trans_le (neg_nonpos.mpr hn),(hb.hn a).trans_le (neg_nonpos.mpr hl),hq⟩
  rw [← Tetrad.einstein_standard]
  exact (W.causal hv hf).trans (sub_nonneg.mp (hp a ha hl hn hq))

lemma free (K : Source.Cut) : SourceFree W U S.M K.T :=
  ⟨fun z hz => h.faraday z hz.1 hz.2.1,fun z hz => h.gauss z hz.1 hz.2.1,
    fun z hz => h.dual z hz.1 hz.2.1⟩

lemma residual (K : Source.Cut) (he : FinallyExpanding S.M K.T) :
    W.ResidualEnergy (Source.segment h.full K he).geometry ν := by
  intro z hz
  obtain ⟨u,v,hu,hv⟩ := h.energy z hz.1 hz.2.1
  exact ⟨_,hu,fun a ha => hv a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2⟩

end Matter

variable (m : Matter S W U A.nu)

lemma evaluated_charged (s : Sample B S O G) (w : ℝ × ℝ) :
    observable W U s m.full (1/3) w = (s.sky m.full).charged W U A.nu w.1 w.2 := by
  simp only [observable,Sample.observable,sub_self,zero_mul,add_zero,Affine.Sky.charged,
    Affine.Sky.aspect_eq]
  rfl

lemma finite (s : Sample B S O G) :
    FiniteReading ((s.sky m.full).charged W U A.nu) A.nu
      (initialCharge S.M W) (S.sheet A.nu).horizon := by
  let he := s.match_chart.expanding s.chart s.good
  let K := Source.segment m.full s.surface he
  have hc := K.charged (s.sky m.full) (m.free s.surface) (m.residual s.surface he) A.nu_pos.le
  rw [← (s.sky m.full).area] at hc
  rw [← s.area m.full]
  exact hc

lemma finite_bound (s : Sample B S O G) :
    let f := observable W U s m.full (1/3)
    Real.sqrt (‖(1/2:ℝ) • ∫ w, f w • LastCut.dir w ∂skyProb‖ ^ 2 +
      mCharged A.nu (initialCharge S.M W) (S.sheet A.nu).horizon ^ 2) ≤
        (∫ w, f w ∂skyProb)/2 := by
  dsimp only
  simp_rw [evaluated_charged m]
  exact (finite m s).bound

include m

theorem bound (hn : A.IsNull) (D : Compactification A W P) (E : Compactification A U P)
    {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z) :
    Real.sqrt (‖A.boundaryDipole‖^2 +
      mCharged A.nu (initialCharge S.M W) (S.sheet A.nu).horizon ^ 2) ≤ A.boundaryEnergy := by
  obtain ⟨_,he,hd⟩ := charge_limit hn D E m.full hf hp (1/3)
  rw [LastCut.energy] at he
  rw [LastCut.dipole] at hd
  apply le_of_tendsto_of_tendsto ((hd.norm.pow 2).add_const _).sqrt he
  exact Eventually.of_forall fun z => finite_bound m (f z)

open AffineChart

/-- The charged AdS comparison uses the conserved initial flux, without
placing any restriction on the observing frame, the charge or the area. -/
theorem boundary {F k : Base → V3} {T : ℝ → V3 → ℝ}
    (D : Compactification A W P) (E : Compactification A U P)
    (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    0 < S.initialRadius ∧ Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 +
      mCharged A.nu (initialCharge S.M W) S.initialRadius ^ 2) ≤ A.boundaryEnergy ∧
    Limit A S.M P ∧
    ∃ (B : A.Atlas) (G : A.GeneratorFlow 5) (f : ℝ → Sample B S O G), Exhausts f ∧
      ∀ τ, LastCut.atCoefficient A.L (LastCut.aspect A)
        (fun z => observable W U (f z) m.full τ) := by
  have hn := hj.isNull
  obtain ⟨G⟩ := Data.generatorFlow hn 5
  obtain ⟨B,_,hB⟩ := SmoothSky.charts hn
  obtain ⟨f,hf,hp⟩ := hj.samples hF hw G hB
  obtain ⟨ha,hi,hv,hl,ht,_⟩ := GaussianEnd.comparison hn m.full hf
  exact ⟨ha,hi,hv,ht,bound m hn D E hf hp,full_limit hn m.full hf hp hl,
    B,G,f,hf,charge_limit hn D E m.full hf hp⟩

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
