module

public import NullPenrose.Uniformization.BondiGraphRigidity
public import NullPenrose.Uniformization.BondiCoulombReading

/-!
# Intrinsic readings on the graph domain

Express the rest-frame isometry and the connection identity directly
in terms of affine cuts and the unscaled luminosity coefficients.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Luminosity NullPenrose.Potential.Schauder NullPenrose.ChargedPenrose

namespace OnGraph

open Light

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (O : Observer) (Y : Smooth.Orders X)
  (h : X.SolvesAbove p C a) (d : SkyFamily.Differentiated X)
  {W U : EM.TwoForm}

local notation "R" => data C O Y h d
local notation "G" => SkyFamily.affine C O Y h.solves d

open Reading Exterior

variable {θ : Voltage} (Z : Test θ) (ω : RN.Angle)

theorem measured_metric {s : ℝ} (hs : 0 ≤ s) :
    let M := (((R).X ω).rotated (Z.angle ω)).M s
    Mᵀ*M = cutMetric C O X Z ω s := by
  rw [←cutMetric_eq C O Y h.solves d]
  let H := rays C O Y h d
  let D := SkyFamily.affine C O Y h.solves d
  have hg := H.ray_gram ω hs
  dsimp only
  rw [D3Ray.rotated_M,←Turn.matrix_transpose,←Turn.matrix_mul]
  change Turn.matrix _ (((H.ray ω).M s)ᵀ * (H.ray ω).M s) = _
  rw [hg,metric,Turn.matrix_smul,←block_lift,←Turn.block_basis]
  ext i j
  change distance O D ω s ^ 2 *
      (O.U (pt (sourceAt O ω)) (angular (pt (sourceAt O ω)) (Smooth.deviation X (position O D ω s))
        (axesBack O Z ω j)) ⬝ᵥ Z.basis ω i) = _
  rw [← dual_dot,dotProduct_comm]
  rfl

theorem measured_connection (s : ℝ) :
    Exterior.components Z ω ((R).W (s,RN.sky ω)) = cutConnection C O X Z ω s := by
  rw [←cutConnection_eq C O Y h.solves d]
  let x := pt (sourceAt O ω)
  let D := SkyFamily.affine C O Y h.solves d
  let S := Y.expansion h.solves
  ext i
  change (O.f x • O.U x (D.connection O S s x)) ⬝ᵥ Z.basis ω i = _
  rw [smul_dotProduct,smul_eq_mul,←dual_dot,dotProduct_comm]
  change O.f x * (D.connection O S s (pt (sourceAt O ω)) ⬝ᵥ axesBack O Z ω i) = _
  have he := D.connection_pair O S s (back_tangent O Z ω i)
  dsimp only at he
  rw [he,shape_eq]
  rfl

theorem marginal_iff :
    (∀ y ∈ S2, (R).p y = 0) ↔ ∀ x : Sph, Compact.graphPressure X C (pt x) = 0 := by
  rw [←Compact.graphPressure_eq C Y h.solves]
  constructor
  · intro hp x
    have hy := O.yp (pt_dot_self x)
    have hi := hp _ hy
    rw [pressure_boost C O Y h d _ hy,O.xy (pt_dot_self x)] at hi
    exact (mul_eq_zero.mp hi).resolve_left ((SkyFamily.affine C O Y h.solves d).scale_pos _ _ _).ne'
  intro hp y hy
  rw [pressure_boost C O Y h d _ hy]
  let x : Sph := ⟨WithLp.toLp 2 (O.x y),
    mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one (O.xp hy))⟩
  exact mul_eq_zero_of_right _ (hp x)

lemma matches_iff (ψ : V3 → ℝ) :
    Exterior.Sheet (R).toComplete Z ψ ↔
      (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Matches C O X Z ψ := by
  rw [←marginal_iff C O Y h d]
  simp only [Matches,measured_eq]
  constructor
  · intro hr
    refine ⟨hr.marginal,hr.potential,fun ω s hs =>
      ⟨(hr.metric ω s hs).trans (measured_metric C O Y h d Z ω hs),?_⟩⟩
    intro ht
    apply (koszul_dual Z ω hr.potential (hr.metric.realized hr.potential) ht _).mp
    rw [←measured_connection C O Y h d]
    exact hr.connection ω s ht
  rintro ⟨hm,hp,he⟩
  have hi : Exterior.Isometric (R).toComplete Z ψ := fun ω s hs =>
    ((he ω s hs).1).trans (measured_metric C O Y h d Z ω hs).symm
  refine ⟨hp,hi,hm,?_⟩
  intro ω s hs
  rw [measured_connection]
  exact (koszul_dual Z ω hp (hi.realized hp) hs _).mpr ((he ω s hs.le).2 hs)

lemma source_vacuum (hv : Vacuum X C) (s : ℝ) (hs : 0 < s) :
    ((R).X ω).j s = 0 ∧ (R).e (s,RN.sky ω) = 0 ∧
      (R).mixed ω s = 0 := by
  let x := sourceAt O ω
  let D := SkyFamily.affine C O Y h.solves d
  let r := D.tilted O s (pt x)
  have hr : C.radius (pt x) ≤ r := by
    apply (le_div_iff₀ (O.fpos _)).mpr
    rw [mul_comm]
    exact (D.rays _).radius_ge hs.le
  obtain ⟨hj,he,hJ⟩ := hv x r hr
  let T := Radiation.fromFields X
  have hj' : T.j (r,pt x) = 0 := hj
  have he' : T.e (r,pt x) = 0 := he
  have hJ' : T.J (r,pt x) = 0 := funext hJ
  change T.j (r,pt x) / D.scale O s (pt x)^2 = 0 ∧ D.incoming O (Y.expansion h.solves) T s (pt x) = 0 ∧
    Momentum.project (axes ω) (O.f (pt x) • O.U (pt x) (D.mixedFlux O T s (pt x))) = 0
  dsimp only [Gauge.incoming,Gauge.mixedFlux,Matter.incoming,Matter.mixed]
  simp only [show D.tilted O s (pt x) = r from rfl,hj',he',hJ',dotProduct_zero,zero_mul,
    mul_zero,zero_div,zero_smul,add_zero,map_zero,smul_zero,true_and]
  ext i
  exact zero_dotProduct _

open scoped ContDiff in
include h d in

theorem smooth_explicit (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))
    (hC : ContDiff ℝ ∞ C.radius) (hY : ContDiff ℝ ∞ Y.H) (hk : Conormal X) :
    let P := Rest.momentum Y.m
    let L := sqrt (‖P.2‖^2 + (C.areaRadius/2)^2)
    ‖P.2‖ < P.1 ∧ L ≤ P.1 ∧
    (P.1 = L ↔ (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Vacuum X C ∧
      ∃ O : Observer, (action O P).2 = 0 ∧
        ∃ (Z : Test uncharged) (ψ : V3 → ℝ), Z.a = C.areaRadius ∧
          ContDiff ℝ ∞ Z.b ∧ ContDiff ℝ ∞ ψ ∧ Matches C O X Z ψ) := by
  obtain ⟨ht,hb,he⟩ := smooth_schwarzschild C Y h d hp hC hY hk
  refine ⟨ht,hb,he.trans ?_⟩
  constructor
  · rintro ⟨O,ho,Z,ψ,ha,⟨hq,hb',-⟩,hs⟩
    obtain ⟨hm,hg⟩ := (matches_iff C O Y h d Z ψ).mp hs.toSheet
    refine ⟨hm,?_,O,ho,Z,ψ,ha,hb',hq,hg⟩
    intro x r hr
    have hr' := hr
    rw [←C.initial O (S := Y.expansion h.solves) d.toOrders.kappa] at hr'
    obtain ⟨hj,he',hJ⟩ := (rays C O Y h d).zero_matter_closed (SkyFamily.regular Y h.solves)
      (fun η s ht => ⟨(hs.vacuum η s ht).1,(hs.vacuum η s ht).2.1⟩) x hr'
    exact ⟨hj,he',fun i => congrFun hJ i⟩
  rintro ⟨hm,hv,O,ho,Z,ψ,ha,hb',hq,hg⟩
  exact ⟨O,ho,Z,ψ,ha,⟨hq,hb',fun _ hx _ hs => sheet_regular hq hb' hx hs⟩,
    (matches_iff C O Y h d Z ψ).mpr ⟨hm,hg⟩,fun η => source_vacuum C O Y h d η hv⟩

local notation "A" => Light.radiation O (G) W U

lemma energy_eq (s : ℝ) : (R).e (s,RN.sky ω) = Energy C O X ω s := by
  let x := O.x (RN.sky ω)
  let T := Radiation.fromFields X
  change (G).incoming O (Y.expansion h.solves) T s x = _
  have hc : (G).cometric O (Y.expansion h.solves) s x = reciprocal
      ((Y.expansion h.solves).A ((G).tilted O s x,x)) := rfl
  simp only [Gauge.incoming,Matter.incoming,Matter.charge,hc,tilt_eq,reciprocal_eq]
  rfl

lemma focus_eq (s : ℝ) : ((R).X ω).j s = Focus C O X ω s := by
  let x := O.x (RN.sky ω)
  change X.j.val ((G).tilted O s x,x) / (G).scale O s x ^ 2 = _
  rw [tilt_eq,factor_eq]
  rfl

lemma signal_eq (ψ : V3 → ℝ) {s : ℝ} (hs : 0 < s) :
    Exterior.Trace (R).toComplete (A) Z ψ ω s ↔ Signal C O X Z W U ψ ω s := by
  rw [Exterior.Trace,star_eq C O Y h.solves d Z ω W U hs.le,energy_eq C O Y h d ω,focus_eq C O Y h d ω]
  simp only [Signal,measured_eq,←lensMap_eq]
  have hF (F : EM.TwoForm) :
      flux O (G) F (s,RN.sky ω) = graphFlux F (Tilt C O X s) (O.x (RN.sky ω)) := by
    rw [flux,tilt_eq]
  simp only [Light.radiation,hF]
  rfl

variable (hs : SourceAbove C (Y.expansion h.solves) (Radiation.fromFields X) W U)

include hs in
theorem charged_iff (ψ : V3 → ℝ) :
    ReissnerNordstrom (R).toComplete (A) Z ψ ↔
      (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Matches C O X Z ψ ∧
        ∀ ω s, 0 < s → Signal C O X Z W U ψ ω s := by
  rw [rn_trace_iff (S := (R).toComplete) (fun η _ ht => hs.cone (rays C O Y h d) (h.tilted O Y d le_rfl) η ht.le),
    matches_iff C O Y h d Z ψ,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun η => forall_congr' fun _ => forall_congr'
      fun ht => signal_eq C O Y h d Z η ψ ht

open scoped ContDiff

def SmoothPullback (C : Cut) (X : Luminosity.Fields) (P : Four) (W U : EM.TwoForm) :=
  ∃ c k : ℝ, c^2+k^2=1 ∧
    charge C (combine c k U W) = total C W U ∧ charge C (combine c (-k) W U) = 0 ∧
    ∃ O : Observer, (action O P).2 = 0 ∧
      ∃ (θ : Voltage) (Z : Test θ) (ψ : V3 → ℝ),
        Z.a = C.areaRadius ∧ RN.charge θ Z.a = total C W U ∧
        ContDiff ℝ ∞ Z.b ∧ ContDiff ℝ ∞ ψ ∧
        (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Reading.Matches C O X Z ψ ∧
          ∀ η s, 0 < s → Reading.Signal C O X Z (combine c (-k) W U) (combine c k U W) ψ η s

include hs d in
theorem charged_explicit (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))
    (hC : ContDiff ℝ ∞ C.radius) (hY : ContDiff ℝ ∞ Y.H) (hk : Conormal X)
    (he : Uniform 4 X.e.val) :
    let P := Rest.momentum Y.m
    let Q := total C W U
    let r := max C.areaRadius Q
    let L := sqrt (‖P.2‖^2 + ((r + Q^2 / r)/2)^2)
    L ≤ P.1 ∧ (P.1 = L ↔ SmoothPullback C X P W U) ∧
      (C.areaRadius < Q → L < P.1) := by
  have hi := smooth_reissner_nordstrom C Y h d hp hC hY hk he hs
  simp only [flat_mass_formula (show 0 ≤ total C W U from Real.sqrt_nonneg _)] at hi
  refine ⟨hi.2.1,hi.2.2.1.trans ?_,hi.2.2.2⟩
  constructor
  · rintro ⟨c,k,hk',he',hb',O,hO,θ,Z,ψ,ha,hq,⟨hψ,hb,-⟩,hh⟩
    exact ⟨c,k,hk',he',hb',O,hO,θ,Z,ψ,ha,hq,hb,hψ,
      (charged_iff C O Y h d Z (hs.rotate hk') ψ).mp hh⟩
  rintro ⟨c,k,hk',he',hb',O,hO,θ,Z,ψ,ha,hq,hb,hψ,hh⟩
  exact ⟨c,k,hk',he',hb',O,hO,θ,Z,ψ,ha,hq,⟨hψ,hb,fun _ hx _ ht => sheet_regular hψ hb hx ht⟩,
    (charged_iff C O Y h d Z (hs.rotate hk') ψ).mpr hh⟩
end OnGraph

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
