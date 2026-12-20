module

public import NullPenrose.Uniformization.FGCommonGeometry

/-!
# Rigidity on the common physical AdS sheet

Pass from the metric on every finite sheet to the actual two-metric in
the common affine gauge. Only continuity of that metric is needed because
the angular derivatives and the time changes have already been controlled.
The converse uses the two-dimensional Gram determinant.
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

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


open AngularFlow

namespace Exhaustion
variable {A : Data} {B : A.Atlas} {a : ℝ} {D : Exhaustion B a} {O : Observer}
  {G : A.GeneratorFlow 1}


open NullPenrose.ShearedFit.Tensor

lemma round_iff {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
    (Q : Endo) (r : ℝ) :
    block U Q = r • (1 : M2) ↔
      ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 → Q u ⬝ᵥ v = r * (u ⬝ᵥ v) := by
  have he (i j) : U j ⬝ᵥ U i = (1:M2) i j := by
    fin_cases i <;> fin_cases j <;> simp [F.hu,F.hv,F.huv,(dotProduct_comm (U 1) _).trans F.huv]
  constructor
  · intro h u v hu hv
    have hb (i j) : Q (U j) ⬝ᵥ U i = r * (U j ⬝ᵥ U i) := by
      rw [he]
      exact congrFun (congrFun h i) j
    rw [Geometry.split F u hu,Geometry.split F v hv]
    simp only [map_add,map_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
      smul_eq_mul,hb]
    ring
  · intro h
    ext i j
    change Q (U j) ⬝ᵥ U i = r * (1:M2) i j
    rw [h _ _ (Screen.tangent F j) (Screen.tangent F i),he]

namespace Common
variable (P : D.Common O G) (h : B.AlignedJets)

/-- The intrinsic Schwarzschild data in the limiting rest frame. -/
structure Schwarzschild (P : D.Common O G) : Prop where
  metric : ∀ x s, 0 ≤ s → ∀ u v : V3, u ⬝ᵥ pt x = 0 → v ⬝ᵥ pt x = 0 →
    P.q x s u ⬝ᵥ v = (a+s)^2 * (u ⬝ᵥ v)
  pressure : ∀ x, P.p₀ x = 0
  torsion : ∀ x, P.w₀ x = 0
  energy : ∀ x s, 0 ≤ s → P.e x s = 0

lemma Schwarzschild.radial (ha : 0 < a) (hs : P.Schwarzschild) :
    (P.gauge h).Radial a := by
  refine ⟨?_,hs.pressure,hs.torsion,hs.energy⟩
  intro x t ht
  obtain ⟨u,v,hf⟩ := CK.frame_at (pt_dot_self x)
  let U := ![u,v]
  have F : Frame (U 0) (U 1) (pt x) := hf
  have hu := (round_iff F _ _).mpr (hs.metric x t ht)
  change Geometry.radius x (P.q x t) = _
  rw [Geometry.radius,Geometry.gramDet,det_block F,hu,Matrix.det_smul,Matrix.det_one,mul_one]
  change Real.sqrt (Real.sqrt (((a+t)^2)^2)) = a + t
  rw [Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (by positivity)]

include P h in
lemma pulled_limit (w : ℝ × ℝ) (i : Fin 2) :
    Tendsto (fun n => Geometry.pulledAxes (D.labels O G n) w i) atTop (𝓝 (axes w i)) :=
  (P.gauge h).derivative (skyPt w) (axes w i) (Screen.tangent (axes_frame w) i)

include P h in
lemma block_limit (w : ℝ × ℝ) (t : ℝ) :
    Tendsto (fun n => block (Geometry.pulledAxes (D.labels O G n) w)
      (P.q ((D.labels O G n).φ (skyPt w)) t)) atTop
      (𝓝 (block (axes w) (P.q (skyPt w) t))) := by
  have h₁ := P.regular.tendsto (skyPt w,t)
  have h₂ : Tendsto (fun n => P.q ((D.labels O G n).φ (skyPt w)) t)
      atTop (𝓝 (P.q (skyPt w) t)) :=
    h₁.comp (((P.clock h).aligned (skyPt w)).prodMk_nhds tendsto_const_nhds)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  exact app_limit ((Diffeo.lower.continuous.tendsto _).comp
    (app_limit h₂ (P.pulled_limit h w j))) (P.pulled_limit h w i)

lemma round_metric (hr : (P.gauge h).Radial a) (w : ℝ × ℝ)
    {t : ℝ} (ht : 0 ≤ t) : block (axes w) (P.q (skyPt w) t) = (a+t)^2 • (1 : M2) := by
  let C := P.clock h
  have hj := C.measure_limit (skyPt w)
  have hlim : Tendsto (fun n => (C.jac n (skyPt w) * t + C.jac n (skyPt w) * a)^2 • (1 : M2))
      atTop (𝓝 ((a+t)^2 • (1 : M2))) := by
    simpa only [one_mul,add_comm t a] using
      (((hj.mul_const t).add (hj.mul_const a)).pow 2).smul_const (1 : M2)
  refine tendsto_nhds_unique (P.block_limit h w t) (hlim.congr' ?_)
  filter_upwards [(C.stop_limit (D.cap_limit O (skyPt w))).eventually (eventually_ge_atTop t)]
    with n hn
  have hs := C.at_time n (skyPt w) ⟨ht,hn⟩
  rw [time_eq _ (pt_skyPt w).symm] at hs
  have hm := P.metric n w _ hs
  dsimp only at hm
  change _ = block _ (P.q _ (C.scale n (skyPt w) * t / C.scale n (skyPt w))) at hm
  rw [mul_div_cancel_left₀ _ (C.expanding _ _).ne',hr.affine.metric n w hs.1,
    hr.affine.scale_eq] at hm
  exact hm

lemma schwarzschild (hr : (P.gauge h).Radial a) : P.Schwarzschild := by
  refine ⟨?_,hr.pressure,hr.torsion,hr.energy⟩
  intro x t ht
  obtain ⟨w,hw⟩ := represents x
  have hx : skyPt w = x := sph_ext hw
  subst x
  exact (round_iff (axes_frame w) _ _).mp (P.round_metric h hr w ht)

include h in
theorem equality_iff (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O) :
    A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ↔ P.Schwarzschild := by
  rw [D.equality_iff hn ha ho (P.gauge h)]
  exact ⟨P.schwarzschild h,Schwarzschild.radial P h ha⟩

include h in
/-- In the fixed observer selected by the limiting momentum and area,
equality holds precisely for round Schwarzschild data on the common sheet.
In the terminal gauges this also determines the limiting optical tensors,
pressure at every level, connection and stress components. -/
theorem boundary (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O) :
    (∀ τ, (∀ᶠ z in 𝓝[>] (0:ℝ), Integrable (B.density τ z) skyMeasure ∧
        Integrable (fun x => B.density τ z x • (x : Fit.E3)) skyMeasure) ∧
      Tendsto (B.energy τ) (𝓝[>] 0) (𝓝 A.boundaryEnergy) ∧
      Tendsto (B.dipole τ) (𝓝[>] 0) (𝓝 A.boundaryDipole)) ∧
    ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ≤ A.boundaryEnergy ∧
    (A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ↔ P.Schwarzschild) ∧
    (P.Schwarzschild ↔ SchwarzschildLimit (D.boosted O) a A.nu) := by
  obtain ⟨hl,ht,hp,he⟩ := D.boundary hn ha ho (P.gauge h)
  have hr := P.equality_iff h hn ha ho
  exact ⟨hl,ht,hp,hr,hr.symm.trans he⟩

end Common
end Exhaustion
end Rest

end NullPenrose.Uniformization.FG
end
