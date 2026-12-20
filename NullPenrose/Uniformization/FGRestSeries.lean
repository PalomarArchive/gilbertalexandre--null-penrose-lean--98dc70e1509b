module

public import NullPenrose.Uniformization.FGRestAttachment

/-!
# A common exhaustion for all observers

Choose actual finite cuts and use the same strip and Maxwell field for
every observing sky. Energy convergence and the tensorial change of
labels give an attached exhaustion in the optimizing sky even when the
original wall labels came from a different observer.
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
open RN.Maxwell.Gauge
open SmoothSky
variable (m : Matter S W U A.nu)

include m

/-- Use an arbitrary observing sky on a strip cut using the labelling
sky. No relation between the observers is needed. -/
lemma arbitrary_cost (V : Observer) (s : Sample B S O G) :
    let F := observable W U s m.full (1/3)
    let E := (∫ w, F w ∂skyProb)/2
    let D := (1/2:ℝ) • ∫ w, F w • LastCut.dir w ∂skyProb
    let Y := strip s m.full
    cost (V.physical Y) (field V Y (fields s m.full W)) A.nu =
      Real.cosh V.t * E + Real.sinh V.t * inner ℝ (WithLp.toLp 2 V.v : Fit.E3) D := by
  dsimp only
  simp_rw [evaluated_charged m,← aspect m]
  rw [← mul_div_cancel_left₀ (cost _ _ _) (by norm_num : (2:ℝ) ≠ 0),
    ← pair_eq,SkyMomentum.pair_eq (continuous_measured _ _ _) V.unit,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

lemma arbitrary_limit (V : Observer) (hn : A.IsNull) (D : Compactification A W P) (E : Compactification A U P)
    {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z) :
    Tendsto (fun z => cost (V.physical (strip (f z) m.full))
      (field V (strip (f z) m.full) (fields (f z) m.full W)) A.nu) (𝓝[>] 0)
      (𝓝 (observedEnergy A V)) := by
  obtain ⟨_,he,hd⟩ := charge_limit hn D E m.full hf hp (1/3)
  rw [LastCut.energy] at he
  rw [LastCut.dipole] at hd
  have hv := (tendsto_const_nhds (x := (WithLp.toLp 2 V.v : Fit.E3))).inner (𝕜 := ℝ) hd
  exact ((he.const_mul (Real.cosh V.t)).add (hv.const_mul (Real.sinh V.t))).congr
    fun _ => (arbitrary_cost m V _).symm

/-- A single sequence of physical cuts works simultaneously for every
observing sky. The actual data on the original affine sheet are
transported to each of them. -/
theorem attached_all (hn : A.IsNull) (D : Compactification A W P) (E : Compactification A U P)
    {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z) :
    ∃ R : Exhaustion B (S.sheet A.nu).horizon,
      Nonempty (R.OnSheet O (restrict G) (S.sheet A.nu)) ∧
      ∀ V : Observer, ∃ L : Series (R.boosted V) (S.sheet A.nu).horizon A.nu (initialCharge S.M W),
        Tendsto L.costAt atTop (𝓝 (observedEnergy A V)) := by
  obtain ⟨u,hu⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  have ht := (realized (B := B) (O := O) (G := G) hn m.full).and hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually ht)
  let z := fun n => u (n+N)
  let Y := fun n => strip (f (z n)) m.full
  let Z := fun n => fields (f (z n)) m.full W
  have hz : Tendsto z atTop (𝓝[>] (0:ℝ)) := hu.comp (tendsto_add_atTop_nat N)
  have hC (n : ℕ) : ∃ C : B.Coordinates (z n), B.SameCut C (Y n) ∧
      Nonempty ((S.sheet A.nu).Restriction (Y n) (LastCut.backToSky C O (restrict G))) :=
    (hN (n+N) (Nat.le_add_left _ _)).1 _ (hN (n+N) (Nat.le_add_left _ _)).2
  choose C hC using hC
  let R : Exhaustion B (S.sheet A.nu).horizon :=
    ⟨z,hz,C,Y,fun n => strip_area _ _,fun n => (hC n).1⟩
  refine ⟨R,⟨fun n => (hC n).2.some⟩,fun V => ?_⟩
  let L : Series (R.boosted V) (S.sheet A.nu).horizon A.nu (initialCharge S.M W) :=
    ⟨R.boosted_area V,fun n => field V (Y n) (Z n),
      fun n => transformed (Y n) (Z n) V (equations m (f (z n))),
      fun n => (boost_total V (Y n) (Z n)).trans (charge _ _ _)⟩
  exact ⟨L,(arbitrary_limit m V hn D E hf hp).comp hz⟩


open AffineChart

/-- Choose the rest observer after constructing the common exhaustion.
This equivalence is available for every initial wall attachment. -/
theorem rest_attachment (hn : A.IsNull) (D : Compactification A W P)
    (E : Compactification A U P) (hal : B.AlignedJets)
    {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z)
    (V : Observer) (hv : RestObserver A (S.sheet A.nu).horizon (initialCharge S.M W) V) :
    let a := (S.sheet A.nu).horizon
    let Q := initialCharge S.M W
    A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mCharged A.nu Q a^2) ↔
      ChargedPenrose.ae A.nu Q ≤ a ∧ RNGeometry (reframe (S.sheet A.nu) O V) a Q := by
  obtain ⟨R,⟨H⟩,hR⟩ := attached_all m hn D E hf hp
  obtain ⟨L,hL⟩ := hR V
  have ha : 0 < (S.sheet A.nu).horizon := (GaussianEnd.comparison hn m.full hf).1
  exact equality_iff (H.reframe V) hal ha (H.reframe_area V) hv L hL

/-- The optimizing observer and the rest-frame criterion exist for
unrestricted Gaussian input labels. -/
theorem rest_boundary {F k : Base → V3} {T : ℝ → V3 → ℝ}
    (D : Compactification A W P) (E : Compactification A U P)
    (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let a := (S.sheet A.nu).horizon
    let Q := initialCharge S.M W
    ∃ V, RestObserver A a Q V ∧
      (A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mCharged A.nu Q a^2) ↔
        ChargedPenrose.ae A.nu Q ≤ a ∧ RNGeometry (reframe (S.sheet A.nu) O V) a Q) := by
  obtain ⟨G⟩ := Data.generatorFlow hj.isNull 5
  obtain ⟨B,hal,hB⟩ := SmoothSky.charts hj.isNull
  obtain ⟨f,hf,hp⟩ := hj.samples hF hw G hB
  obtain ⟨V,hV⟩ := rest_observer A (S.sheet A.nu).horizon (initialCharge S.M W)
  exact ⟨V,hV,rest_attachment m hj.isNull D E hal hf hp V hV⟩

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
