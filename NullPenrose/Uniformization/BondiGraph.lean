module

public import NullPenrose.Uniformization.BondiPencil

/-!
# Terminal graph geometry on a round sheet

The relative connection, torsion and terminal angular derivatives all
vanish. This computes the curvature and the pressure integral on the
sphere directly from the fitted sheet.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.SphericalSheet

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit NullPenrose.NullConstraints
open Tensor
open Screen (Base)
open Polar FiniteInequality

variable {a R : ℝ} (ha : 0 < a) (hR : a < R)

variable (e : ℝ → ℝ) (hc : Continuous e) (hn : ∀ s ∈ Icc 0 (R-a), 0 ≤ e s)

local notation "K" => Physical.fitted (physical ha hR e hc hn)

lemma trans_zero (A : Endo) : Screen.trans A 0 = 0 := by
  funext i
  simp [Screen.trans]

lemma coefficient (z : Base) :
    (K).C z = (z.1 + a) • ContinuousLinearMap.id ℝ V3 := by
  change (z.1 + (R - (R - a))) • ContinuousLinearMap.id ℝ V3 + (R-a-z.1) • (0:Endo) = _
  simp

lemma angular {z : Base} (u : V3) : fderiv ℝ (K).C z (0,u) = 0 := by
  have h := fderiv_slice ((physical ha hR e hc hn).fitted_smooth.C_C2.differentiable
    (by norm_num) z)
  have hh : (fun y => (K).C (z.1, y)) = fun _ => (z.1 + a) • ContinuousLinearMap.id ℝ V3 :=
    funext fun _ => coefficient ha hR e hc hn _
  rw [← h, hh]
  simp

lemma columns_zero (z : Base) : Screen.columns (K).C z = 0 := by
  ext i
  simp [Screen.columns, Screen.tr, angular ha hR e hc hn]

lemma H_zero : (K).H = 0 := by
  funext z
  simp [GraphCoframe.H, columns_zero ha hR e hc hn, Screen.flux, tproj]

lemma torsion_zero : (K).torsion = 0 := rfl

lemma J_zero : (K).J (K).torsion = 0 := by
  funext z
  simp [GraphCoframe.J, Screen.star, trans_zero, Screen.flux, tproj,
    torsion_zero ha hR e hc hn]

lemma k_zero (x : V3) : (K).k x = 0 := by
  change tgrad (fun _ => R-a) x = 0
  rw [tgrad_const]; rfl

lemma du_zero (x : V3) : (K).du x = 0 := by
  change tgrad (fun _ => R-(R-a)) x = 0
  rw [tgrad_const]; rfl

lemma Hg_zero : (K).Hg = 0 := by
  funext x
  simp [GraphCoframe.Hg, GraphCoframe.dR, k_zero ha hR e hc hn, du_zero ha hR e hc hn]

lemma graph_gauss (θ φ : ℝ) : R ^ 2 * (K).Kg θ φ = 1 := by
  have hp := ha.trans hR
  rw [GraphCoframe.Kg, Hg_zero ha hR e hc hn, terminal_radius ha hR e hc hn]
  simp [divS, hp.ne']

lemma trace_zero (x : V3) : (physical ha hR e hc hn).outerTrace x = 0 := by
  rw [Physical.outerTrace]
  change 0 - _ • Screen.trans _ (tgrad (fun _ => R-a) x) = 0
  simp [tgrad_const, trans_zero]

lemma Z_zero : (K).Z = 0 := by
  funext x
  have ht : (K).fields.Wout ((K).T x) x = 0 :=
    ((physical ha hR e hc hn).tail_at_graph x).trans (trace_zero ha hR e hc hn _)
  simp [FittedMomentumCone.Z, ht, du_zero ha hR e hc hn, tproj]

lemma graph_level (θ φ : ℝ) : (K).pg 0 θ φ = (K).levelP 0 (R-a) θ φ := by
  have hh : lapS (K).T θ φ = 0 := by
    change lapS (fun _ => R-a) θ φ = 0
    rw [lapS_div contDiff_const, tgrad_const]
    simp [divS]
  simp [FittedMomentumCone.pg, FittedMomentumCone.wk, GraphCoframe.k2, hh, k_zero ha hR e hc hn]
  rfl

lemma cross (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (R-a)) :
    (K).cross 0 s θ φ = (s+a)^2 * e s - 1 := by
  have hp := add_pos_of_nonneg_of_pos hs.1 ha
  have hr := level_radius ha hR e hc hn (θ,φ) hs
  have hq : (K).q (s, nVec θ φ) = (s+a)^2 := by
    rw [← (K).r_sq, show (K).r (s, nVec θ φ) = s + a from hr]
  have he : (K).innerMatter s θ φ = e s := by
    rw [(K).innerMatter_eq _ _ hs]
    exact ite_eq_left hs.2
  change (K).rad s θ φ = s+a at hr
  rw [FittedMomentumCone.cross, hr, he, GraphCoframe.gauss, GraphCoframe.divergence,
    GraphCoframe.square, hq, H_zero ha hR e hc hn, J_zero ha hR e hc hn]
  simp [jdiv]
  field_simp
  ring

theorem graph_pressure (θ φ : ℝ) (z : ℝ → ℝ) (hz : z a = a)
    (hd : ∀ t ∈ Icc 0 (R-a), HasDerivAt z ((t+a)^2 * e t) (t+a)) :
    R ^ 2 * (K).pg 0 θ φ = z R - R := by
  have hpos := sub_pos.mpr hR
  have ht := level_radius ha hR e hc hn (θ,φ) ⟨hpos.le,le_rfl⟩
  change (K).rad (R-a) θ φ = R-a+a at ht
  rw [sub_add_cancel] at ht
  have hi : (∫ s in (0:ℝ)..(R-a), (K).cross 0 s θ φ) =
      ∫ s in (0:ℝ)..(R-a), (s+a)^2 * e s - 1 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hpos.le]
    exact fun s hs => cross ha hR e hc hn θ φ hs
  have hj : (∫ s in (0:ℝ)..(R-a), (s+a)^2 * e s - 1) =
      (z (R-a+a) - (R-a+a)) - (z (0+a) - (0+a)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => z (s+a) - (s+a))
    · rw [uIcc_of_le hpos.le]
      intro s hs
      have h := (hasDerivAt_id' s).add_const a
      simpa only [mul_one] using! ((hd _ hs).comp s h).sub h
    · exact ((((continuous_id.add continuous_const).pow 2).mul hc).sub
        continuous_const).intervalIntegrable _ _
  rw [graph_level ha hR e hc hn, FittedMomentumCone.levelP, ht,
    mul_div_cancel₀ _ (pow_ne_zero _ (ha.trans hR).ne'), FittedMomentumCone.scaledPressure,
    hi, hj, sub_add_cancel, zero_add, hz, sub_self, sub_zero,
    show (K).p (nVec θ φ) = 0 from rfl, mul_zero, zero_add]

end NullPenrose.Uniformization.Bondi.SphericalSheet
