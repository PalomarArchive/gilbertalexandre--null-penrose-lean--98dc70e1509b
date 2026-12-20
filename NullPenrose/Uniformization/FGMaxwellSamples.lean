module

public import NullPenrose.Uniformization.FGMaxwellPrice


/-!
# The charged comparison in a common observing frame

The finite physical sheet uses the Gaussian pressure and Maxwell data
before any change of observer. Its observed cost after the fixed boost
converges to the corresponding component of the boundary four-vector.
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

/-- Use the actual Gaussian pressure at every affine level. -/
def strip (s : Sample B S O G) (h : S.Hypotheses A.nu) : Physical :=
  (s.metric h).induced (s.torsion h) (s.energy h) (GaussianEnd.pressure (s.admissible h))
    (Trace.torsion_C1 (s.sky h)) (stress_cont (s.admissible h))
    (pressure_cont (s.admissible h)) (dominant (s.admissible h)) (pressure_initial (s.admissible h))

def fields (s : Sample B S O G) (h : S.Hypotheses A.nu) (W : TwoForm) :=
  (s.sky h).field W

lemma strip_area (s : Sample B S O G) (h : S.Hypotheses A.nu) :
    (strip s h).aC = (S.sheet A.nu).horizon := by
  exact ((s.metric h).induced_area (s.torsion h) (s.energy h) (GaussianEnd.pressure (s.admissible h))
    (Trace.torsion_C1 (s.sky h)) (stress_cont (s.admissible h))
    (pressure_cont (s.admissible h)) (dominant (s.admissible h)) (pressure_initial (s.admissible h))).trans (s.area h)

lemma charge (s : Sample B S O G) (h : S.Hypotheses A.nu) (W : TwoForm) :
    (fields s h W).totalCharge (strip s h) = initialCharge S.M W := by
  exact ((s.metric h).induced_charge (s.torsion h) (s.energy h) (GaussianEnd.pressure (s.admissible h))
    (Trace.torsion_C1 (s.sky h)) (stress_cont (s.admissible h))
    (pressure_cont (s.admissible h)) (dominant (s.admissible h)) (pressure_initial (s.admissible h)) (fields s h W)).trans
      ((s.sky h).charge_eq W)

lemma equations (s : Sample B S O G) :
    (fields s m.full W).Equations (strip s m.full) := by
  let Y := s.sky m.full
  let H := s.admissible m.full
  have hs := paired_input Y.input (m.free s.surface).paired
  have hm := remaining_input Y.input (m.residual s.surface
    (s.match_chart.expanding s.chart s.good)).remaining
  exact (s.metric m.full).induced_equations (s.torsion m.full) (s.energy m.full)
    (GaussianEnd.pressure H) (Trace.torsion_C1 Y) (stress_cont H) (pressure_cont H)
    (dominant H) (pressure_initial H) (fields s m.full W) hs.closedFields
    (hm.remaining H.dominant.convergence)

lemma aspect (s : Sample B S O G) :
    measured (strip s m.full) (fields s m.full W) A.nu = (s.sky m.full).charged W U A.nu := by
  let h := m.full
  exact ((s.metric h).induced_aspect (s.torsion h) (s.energy h) (GaussianEnd.pressure (s.admissible h))
    (Trace.torsion_C1 (s.sky h)) (stress_cont (s.admissible h))
    (pressure_cont (s.admissible h)) (dominant (s.admissible h)) (pressure_initial (s.admissible h)) (fields s h W) _
      (cross (s.admissible h))).trans ((s.sky m.full).charged_eq (m.free s.surface) (s.admissible m.full)).symm

lemma realized (hn : A.IsNull) (h : S.Hypotheses A.nu) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ s : Sample B S O G, s.atZ = z →
      ∃ C : B.Coordinates z, B.SameCut C (strip s h) ∧ Nonempty
        ((S.sheet A.nu).Restriction (strip s h) (LastCut.backToSky C O (restrict G))) := by
  filter_upwards [LastCut.Matching.transformed B hn] with z ht s hs
  subst z
  let Y := s.sky h
  let H := s.admissible h
  let q := s.metric h
  let W := s.torsion h
  let e := s.energy h
  let p := GaussianEnd.pressure H
  have hW := Trace.torsion_C1 Y
  have he := stress_cont H
  have hp := pressure_cont H
  have hd := dominant H
  have h₀ := pressure_initial H
  obtain ⟨C,σ,hm,⟨M⟩⟩ := (s.consistent h).match_cut
  obtain ⟨hr,hw,hp'⟩ := ht hm
  refine ⟨C,⟨?_,?_,?_⟩,⟨M.induced hW he hp hd h₀ (fun _ => rfl)⟩⟩
  · intro x
    obtain ⟨θ,φ,hx⟩ := exists_nVec_eq (pt_dot_self x)
    rw [← hr,← hx]
    exact q.induced_size W e p hW he hp hd h₀ θ φ
  · intro x v hv
    rw [hw x v hv]
    obtain ⟨θ,φ,hx⟩ := exists_nVec_eq (pt_dot_self (B.angle s.atZ x))
    rw [← hx]
    exact congrArg (fun w => w ⬝ᵥ fderiv ℝ C.F (pt x) v)
      (q.graph_connection W e p hW he hp hd h₀ (θ,φ)).symm
  · intro θ φ
    exact (q.graph_pressure W e p hW he hp hd h₀ _ A.nu (q.intrinsicGauss_eq _) (cross H) θ φ).trans
      ((Trace.pressure_eq Y H θ φ).trans ((Trace.prescribed_eq Y H θ φ).symm.trans (hp' θ φ)))

lemma boosted_cost (s : Sample B S O G) :
    let F := observable W U s m.full (1/3)
    let E := (∫ w, F w ∂skyProb)/2
    let D := (1/2:ℝ) • ∫ w, F w • LastCut.dir w ∂skyProb
    let Y := strip s m.full
    cost (O.physical Y) (field O Y (fields s m.full W)) A.nu =
      Real.cosh O.t * E + Real.sinh O.t * inner ℝ (WithLp.toLp 2 O.v : Fit.E3) D := by
  dsimp only
  simp_rw [evaluated_charged m,← aspect m]
  rw [← mul_div_cancel_left₀ (cost _ _ _) (by norm_num : (2:ℝ) ≠ 0),
    ← pair_eq,SkyMomentum.pair_eq (continuous_measured _ _ _) O.unit,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

lemma boosted_limit (hn : A.IsNull) (D : Compactification A W P) (E : Compactification A U P)
    {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z) :
    Tendsto (fun z => cost (O.physical (strip (f z) m.full))
      (field O (strip (f z) m.full) (fields (f z) m.full W)) A.nu) (𝓝[>] 0)
      (𝓝 (observedEnergy A O)) := by
  obtain ⟨_,he,hd⟩ := charge_limit hn D E m.full hf hp (1/3)
  rw [LastCut.energy] at he
  rw [LastCut.dipole] at hd
  have hv := (tendsto_const_nhds (x := (WithLp.toLp 2 O.v : Fit.E3))).inner (𝕜 := ℝ) hd
  exact ((he.const_mul (Real.cosh O.t)).add (hv.const_mul (Real.sinh O.t))).congr
    fun _ => (boosted_cost m _).symm

include m

/-- A sequence of actual finite observations, normalized in the fixed
boosted coordinates. Every comparison uses the same affine metric, the
same stress tensor and the same initial electric and magnetic flux. -/
theorem exhaustion (hn : A.IsNull) (D : Compactification A W P) (E : Compactification A U P)
    {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z) :
    ∃ (R : Exhaustion B (S.sheet A.nu).horizon)
      (L : Series (R.boosted O) (S.sheet A.nu).horizon A.nu (initialCharge S.M W)),
      Nonempty (R.OnSheet O (restrict G) (S.sheet A.nu)) ∧
      Tendsto L.costAt atTop (𝓝 (observedEnergy A O)) := by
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
  let L : Series (R.boosted O) (S.sheet A.nu).horizon A.nu (initialCharge S.M W) :=
    ⟨R.boosted_area O,fun n => field O (Y n) (Z n),
      fun n => transformed (Y n) (Z n) O (equations m (f (z n))),
      fun n => (boost_total O (Y n) (Z n)).trans (charge _ _ _)⟩
  exact ⟨R,L,⟨fun n => (hC n).2.some⟩,(boosted_limit m hn D E hf hp).comp hz⟩

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
