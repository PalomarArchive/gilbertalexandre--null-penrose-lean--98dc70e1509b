module

public import NullPenrose.Uniformization.FGFinite

public import NullPenrose.ShearedComplete.MetricInvariant

/-!
# AdS limits expressed entirely on finite metric strips

The endpoint pressure, Gauss curvature, divergence and norm in this
formulation are computed from the level metrics, transverse pressure,
normal connection and actual tilted graph. T is the compact radial
trace with the graph tangent held fixed. U is the timelike expansion
times L. The FG metric supplies the pointwise hypotheses below.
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


namespace LastCut

open Screen (Base)

abbrev Sky := ℝ × ℝ

/-- The five geometric estimates, the scale estimate and identification
of the transverse expansion on the physical graph. -/
def Readings (L M z : ℝ) (H T U : Sky → ℝ) (S : ScreenMetric) (W : Base → V3)
    (p : Base → ℝ) : Prop :=
  ∀ w : Sky, let x := nVec w.1 w.2
    let r := S.R x
    let Z := S.rawZ W
    |H w| ≤ M ∧ |z*r/L - (1-z^2/4)| ≤ M*z^3 ∧
    |T w - (-2*z + 3*z^2*H w)| ≤ M*z^3 ∧ |U w| ≤ M*z^3 ∧
    |L^2*S.rawKg w.1 w.2 - z^2| ≤ M*z^4 ∧
    |L^2 * (divS Z w.1 w.2/r^2)| ≤ M*z^4 ∧
    |L^2 * ((Z x ⬝ᵥ Z x)/r^2)| ≤ M*z^4 ∧
    4 * L^2 * S.rawPg W p w.1 w.2 = r * ((U w)^2 - (2 - z/2*T w)^2)

/-- Actual finite observation with arbitrary coefficient τ. -/
def observable (S : ScreenMetric) (W : Base → V3) (p : Base → ℝ) (L τ : ℝ) (w : Sky) :=
  let x := nVec w.1 w.2
  S.rawMeasured W p (1/L^2) w.1 w.2 +
    (τ-1/3) * S.R x * (S.rawZ W x ⬝ᵥ S.rawZ W x)

def constant (M τ : ℝ) :=
  max ((M + 1) * ((M + 2) ^ 2 + (M + 2) + 1)) (fConst M M τ)

def bound (L M τ : ℝ) := L * (3 / 2 * constant M τ * M + (1 + constant M τ) * constant M τ)

variable {L M z : ℝ} {H T U : Sky → ℝ} {S : ScreenMetric} {W : Base → V3} {e p : Base → ℝ}

/-- The cancellation estimate in dimensionless normalizations. -/
lemma cancellation {h r t u k d q b : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hz : 0 < z)
    (hz₁ : z ≤ 1) (hr : 0 < r) (hh : |h| ≤ M) (hR : |z*r/L - (1-z^2/4)| ≤ M*z^3)
    (hT : |t - (-2*z + 3*z^2*h)| ≤ M*z^3) (hU : |u| ≤ M*z^3)
    (hK : |L^2*k - z^2| ≤ M*z^4) (hD : |L^2*(d/r^2)| ≤ M*z^4)
    (hZ : |L^2*(q/r^2)| ≤ M*z^4)
    (hp : 4*L^2*b = r*(u^2 - (2 - z/2*t)^2)) (τ : ℝ) :
    |r^3*k + r^2*b + r*d + r*q/3 + 1/L^2*r^3 + (τ-1/3)*r*q - 3*L/2*h| ≤
      bound L M τ * z := by
  let F := fgFlux τ z t u (L^2*k) (L^2*(d/r^2)) (L^2*(q/r^2)) / L^2
  have hF : |L^2*F - 3/2*z^3*h| ≤ constant M τ*z^4 := by
    rw [show L^2*F = _ from mul_div_cancel₀ _ (pow_ne_zero 2 hL.ne')]
    exact (fgFlux_bound hz.le hz₁ hM hh hT hU hK hD hZ).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hx := (scaled_radius_cube hz.le hz₁ hM hR).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ (fConst M M τ)) (sq_nonneg _))
  have hc : 0 ≤ constant M τ := le_trans (by positivity) (le_max_left _ _)
  have hm := density_bound hL hz hz₁ hc hh hx hF
  have hpoly : L^3 * (z*r/L)^3 / z^3 * F =
      r^3*k + r^2*b + r*d + r*q/3 + 1/L^2*r^3 + (τ-1/3)*r*q := by
    rw [show L^3 * (z*r/L)^3 / z^3 = r^3 by field_simp]
    unfold F fgFlux
    field_simp
    linear_combination -12*r*hp
  rw [hpoly] at hm
  exact hm

theorem Readings.estimate (h : Readings L M z H T U S W p)
    (hL : 0 < L) (hM : 0 ≤ M) (hz : 0 < z) (hz₁ : z ≤ 1) (τ : ℝ) (w : Sky) :
    |observable S W p L τ w - 3*L/2*H w| ≤ bound L M τ*z := by
  obtain ⟨hh,hr,ht,hu,hk,hd,hq,hp⟩ := h w
  exact cancellation hL hM hz hz₁ (S.hR _ (nVec_dot_self _ _)) hh hr ht hu hk hd hq hp τ

lemma observable_cont (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x, x ⬝ᵥ x = 1 → 0 ≤ p (0,x))
    (hc : S.Cross S.intrinsicGauss W e p (1/L^2)) (τ : ℝ) :
    Continuous (observable S W p L τ) := by
  obtain ⟨A,ha,heq⟩ := S.extend_Z W hW
  have hz : Continuous (fun w : Sky => S.rawZ W (nVec w.1 w.2)) :=
    (ha.continuous.comp continuous_nVec).congr (fun w =>
      (heq _ (nVec_dot_self w.1 w.2)).eq_of_nhds)
  exact (S.measured_cont W e p hW he hp hd hp₀ hc).add
    ((continuous_const.mul (S.size.continuous.comp continuous_nVec)).mul (hz.dotProduct hz))

def dir (w : Sky) : Fit.E3 := WithLp.toLp 2 (nVec w.1 w.2)

def chargeE (L : ℝ) (H : Sky → ℝ) : ℝ := 3*L/4 * ∫ w, H w ∂skyProb
def chargeD (L : ℝ) (H : Sky → ℝ) : Fit.E3 := (3*L/4) • ∫ w, H w • dir w ∂skyProb

def atCoefficient (L : ℝ) (H : Sky → ℝ) (F : ℝ → Sky → ℝ) : Prop :=
  (∀ᶠ z in 𝓝[>] (0:ℝ), Integrable (F z) skyProb ∧
    Integrable (fun w => F z w • dir w) skyProb) ∧
    Tendsto (fun z => (∫ w, F z w ∂skyProb)/2) (𝓝[>] 0) (𝓝 (chargeE L H)) ∧
    Tendsto (fun z => (1/2:ℝ) • ∫ w, F z w • dir w ∂skyProb) (𝓝[>] 0) (𝓝 (chargeD L H))

lemma vector_integrable (h : Continuous H) : Integrable (fun w => H w • dir w) skyProb :=
  SkyMomentum.int_dipole (F := fun θ φ => H (θ,φ)) h

theorem atCoefficient_of_bound {F : ℝ → Sky → ℝ} {B : ℝ} (hH : Continuous H)
    (h : ∀ᶠ z in 𝓝[>] (0:ℝ), Continuous (F z) ∧ ∀ w, |F z w - 3*L/2*H w| ≤ B*z) :
    atCoefficient L H F := by
  refine ⟨h.mono fun _ hz => ⟨integrable_skyProb hz.1.continuousOn,vector_integrable hz.1⟩,?_⟩
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hi (z : ℝ) (hz : z ∈ Ioo 0 δ) : Integrable (F z) skyProb :=
    integrable_skyProb (h hz).1.continuousOn
  have hi₀ := (integrable_skyProb hH.continuousOn).const_mul (3*L/2)
  have hv : Continuous dir := (PiLp.continuous_toLp 2 _).comp continuous_nVec
  have hunit (w : Sky) : ‖dir w‖ ≤ 1 := by
    rw [dir,← skyPt_coe]
    exact (mem_sphere_zero_iff_norm.mp (skyPt w).property).le
  have he := boundary_charge_tendsto hδ hi hi₀
    (aestronglyMeasurable_const (b := (1:ℝ))) (fun _ => (norm_one (α := ℝ)).le) (fun _ hz => (h hz).2)
  have hd := boundary_charge_tendsto hδ hi hi₀ hv.aestronglyMeasurable hunit (fun _ hz => (h hz).2)
  simp only [smul_eq_mul,mul_one,integral_const_mul] at he
  simp only [mul_smul,integral_smul] at hd
  constructor
  · convert he.div_const 2 using 2
    unfold chargeE
    ring
  · convert hd.const_smul (1/2:ℝ) using 2
    unfold chargeD
    rw [smul_smul]
    congr 1
    ring

/-- The limiting charge and invariant Penrose bound for a family of
normalized physical strips carrying the FG cut estimates. -/
theorem boundary {L M a : ℝ} {H : Sky → ℝ} (T U : ℝ → Sky → ℝ)
    (S : ℝ → ScreenMetric) (W : ℝ → Base → V3) (e p : ℝ → Base → ℝ)
    (hL : 0 < L) (ha : 0 < a) (hM : 0 ≤ M) (hH : Continuous H)
    (hc : ∀ᶠ z in 𝓝[>] (0:ℝ), ContDiff ℝ 1 (W z) ∧ Continuous (e z) ∧ Continuous (p z) ∧
      (S z).Dominant (W z) (e z) ∧ (∀ x, x ⬝ᵥ x = 1 → 0 ≤ p z (0,x)) ∧
      (S z).Cross (S z).intrinsicGauss (W z) (e z) (p z) (1/L^2) ∧
      (S z).aC = a ∧ Readings L M z H (T z) (U z) (S z) (W z) (p z)) :
    Integrable H skyProb ∧ Integrable (fun w => H w • dir w) skyProb ∧
      ‖chargeD L H‖ < chargeE L H ∧
      Real.sqrt (‖chargeD L H‖^2 + ((a+a^3/L^2)/2)^2) ≤ chargeE L H ∧
      ∀ τ, atCoefficient L H (fun z => observable (S z) (W z) (p z) L τ) := by
  have hl (τ : ℝ) : atCoefficient L H (fun z => observable (S z) (W z) (p z) L τ) := by
    apply atCoefficient_of_bound (B := bound L M τ) hH
    filter_upwards [hc,Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with z hz hs
    obtain ⟨hw,he,hp,hd,h₀,hx,_,hr⟩ := hz
    exact ⟨observable_cont hw he hp hd h₀ hx τ,hr.estimate hL hM hs.1 hs.2.le τ⟩
  have hb : Real.sqrt (‖chargeD L H‖^2 + ((a+a^3/L^2)/2)^2) ≤ chargeE L H := by
    obtain ⟨_,he,hd⟩ := hl (1/3)
    apply le_of_tendsto_of_tendsto ((hd.norm.pow 2).add_const _).sqrt he
    filter_upwards [hc] with z hz
    obtain ⟨hw,hE,hp,hD,h₀,hx,hA,_⟩ := hz
    have hi := (S z).invariant _ _ _ hw hE hp hD h₀ hx (by positivity)
    rw [show mν (1/L^2) (S z).aC = (a+a^3/L^2)/2 by rw [hA,mν]; ring] at hi
    simp only [observable,sub_self,zero_mul,add_zero]
    exact hi
  have hm : 0 < (a + a^3/L^2)/2 := by positivity
  exact ⟨integrable_skyProb hH.continuousOn,vector_integrable hH,
    (Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (sq_pos_of_pos hm))).trans_le hb,hb,hl⟩

end LastCut

end NullPenrose.Uniformization.FG
end
