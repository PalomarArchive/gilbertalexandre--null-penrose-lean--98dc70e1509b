module

public import NullPenrose.Uniformization.FGMeasured

/-!
# Physical realization of the aligned FG estimates

For each metric strip identified at its endpoint with the physical null
graph, the FG hypotheses in the finite-cut limit theorem follow directly
from the metric, the common angular chart and the two expansion laws.
No asymptotic bounds for the observed fields are needed here.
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



variable {A : Data} {B : A.Atlas} {z a : ℝ} {P : Physical}

/-- The uniformized last metric, connection and transverse expansion
agree at an identified physical endpoint. The cross equation holds on
the open metric strip. -/
def Compatible (B : A.Atlas) (z a : ℝ) (S : ScreenMetric)
    (W : Base → V3) (e p : Base → ℝ) : Prop :=
  ∃ (hw : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (h₀ : ∀ x, x ⬝ᵥ x = 1 → 0 ≤ p (0,x)),
    S.Cross S.intrinsicGauss W e p A.nu ∧ S.aC = a ∧
    ∃ C : B.Coordinates z, B.SameCut C (S.induced W e p hw he hp hd h₀)

/-- The actual FG coefficient in a fixed sky chart. -/
def aspect (A : Data) (w : Sky) := A.boundaryTT (skyPt w)
def compactTrace (B : A.Atlas) (z : ℝ) (w : Sky) := A.T (B.point z (skyPt w))
def timelikeTrace (B : A.Atlas) (z : ℝ) (w : Sky) := A.timeTrace (B.point z (skyPt w))

lemma aspect_cont (A : Data) : Continuous (aspect A) :=
  A.boundaryTT.continuous.comp continuous_skyPt

lemma scalars {C : B.Coordinates z} (h : B.SameCut C P) (w : Sky) :
    let p := B.point z (skyPt w)
    let x := nVec w.1 w.2
    let R := P.fitted.R x
    contract A.qInv A.Ric p / 2 = P.fitted.Kg w.1 w.2 ∧
    A.divergence (fun q => A.qInv q *ᵥ A.Z q) p = divS P.fitted.Z w.1 w.2 / R^2 ∧
    A.Z p ⬝ᵥ A.qInv p *ᵥ A.Z p = (P.fitted.Z x ⬝ᵥ P.fitted.Z x) / R^2 := by
  let x := (B.angle z).symm (skyPt w)
  let D := C.chart (fittedMetric P) h.radius
  have hm : D.y (cut z x) = nVec w.1 w.2 := by
    rw [Chart.y_eq]
    change pt (B.angle z ((B.angle z).symm (skyPt w))) = _
    rw [Homeomorph.apply_symm_apply,pt_skyPt]
  refine ⟨D.gauss_target hm,h.form.div_target hm,?_⟩
  have he := h.form.norm_target x
  dsimp only [Chart.r] at he
  rw [show D.y (cut z x) = _ from hm] at he
  exact he

lemma readings_of_match {Y : FGCuts Sph} (hm : B.Matches Y) (hz : z ∈ Ioo 0 Y.z₀)
    (hy : ∀ x, Y.T z x = A.T (B.point z x) ∧ Y.U z x = A.timeTrace (B.point z x) ∧
      Y.K z x = A.gauss (B.point z x) ∧ Y.D z x = A.divZ (B.point z x) ∧
      Y.Z z x = A.normSq (B.point z x))
    (hdiv : ∀ x, let p := cut z x
      A.divZ p = A.L ^ 2 * A.divergence (fun q => A.qInv q *ᵥ A.Z q) p)
    (hprod : ∀ x, let p := cut z x
      A.L ^ 2 * (A.mean A.ell p * A.mean A.inward p / 2) =
        (A.timeTrace p ^ 2 - A.normal p ^ 2) / 4)
    {S : ScreenMetric} {W : Base → V3} {e p : Base → ℝ}
    (hc : Compatible B z a S W e p) :
    Readings A.L (max Y.C ‖A.boundaryTT‖) z (aspect A) (compactTrace B z) (timelikeTrace B z)
      S W p := by
  obtain ⟨hw,he,hp,hd,h₀,hx,_,C,h⟩ := hc
  intro w
  let Q := S.induced W e p hw he hp hd h₀
  let y := skyPt w
  let b := B.point z y
  let u := (B.angle z).symm y
  let x := nVec w.1 w.2
  have hr : Q.fitted.R x = S.R x := S.induced_size W e p hw he hp hd h₀ w.1 w.2
  have hr' : Q.fitted.R x = B.radius z y :=
    (congrArg Q.fitted.R (pt_skyPt w)).symm.trans (h.radius y)
  have hk : Q.fitted.Kg w.1 w.2 = S.rawKg w.1 w.2 := S.graph_curvature W e p hw he hp hd h₀ _ _
  have hD : divS Q.fitted.Z w.1 w.2 = divS (S.rawZ W) w.1 w.2 :=
    S.graph_divergence W e p hw he hp hd h₀ _ _
  have hZ : Q.fitted.Z x = S.rawZ W x := S.graph_connection W e p hw he hp hd h₀ w
  have hP : Q.fitted.pg A.nu w.1 w.2 = S.rawPg W p w.1 w.2 :=
    S.graph_pressure W e p hw he hp hd h₀ _ A.nu (S.intrinsicGauss_eq (S.convergence hd)) hx _ _
  obtain ⟨h₁,h₂,h₃⟩ := scalars h w
  have hK : A.gauss b = A.L^2 * S.rawKg w.1 w.2 := by
    rw [Data.gauss_eq,h₁,hk]
  have hD' : A.divZ b = A.L^2 * (divS (S.rawZ W) w.1 w.2 / S.R x ^ 2) := by
    rw [show A.divZ b = A.L^2 * A.divergence (fun q => A.qInv q *ᵥ A.Z q) b from hdiv u,h₂,hD,hr]
  have hZ' : A.normSq b = A.L^2 * ((S.rawZ W x ⬝ᵥ S.rawZ W x) / S.R x ^ 2) := by
    rw [Data.normSq_eq,h₃,hZ,hr]
  have hscale : z*S.R x/A.L = Y.scale z y := by
    have hL := A.length
    have hz₀ := hz.1
    rw [← hr,hr',Data.Atlas.radius,hm.radius]
    field_simp
  obtain ⟨ht,hu,hk',hd',hz'⟩ := hy y
  have mul (k : ℕ) : Y.C*z^k ≤ max Y.C ‖A.boundaryTT‖*z^k :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hz.1.le _)
  dsimp only [aspect,compactTrace,timelikeTrace]
  refine ⟨(A.boundaryTT.norm_coe_le_norm y).trans (le_max_right _ _),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show z*S.R (nVec w.1 w.2)/A.L = _ from hscale]
    exact (Y.hscale z hz y).2.trans (mul 3)
  · have ht' := Y.hT z hz y
    rw [ht,hm.aspect] at ht'
    exact ht'.trans (mul 3)
  · rw [← hu]
    exact (Y.hU z hz y).trans (mul 3)
  · rw [← hK,← hk']
    exact (Y.hK z hz y).trans (mul 4)
  · rw [← hD',← hd']
    exact (Y.hD z hz y).trans (mul 4)
  · rw [← hZ',← hz',abs_of_nonneg (Y.hZ z hz y).1]
    exact (Y.hZ z hz y).2.trans (mul 4)
  · rw [← hP,h.pressure,show S.R (nVec w.1 w.2) = B.radius z y from hr.symm.trans hr']
    change 4 * A.L ^ 2 * (B.radius z y * (A.mean A.ell b * A.mean A.inward b / 2)) =
      B.radius z y * (A.timeTrace b ^ 2 - A.normal b ^ 2)
    have hpr : A.L^2 * (A.mean A.ell b * A.mean A.inward b / 2) =
        (A.timeTrace b ^ 2 - A.normal b ^ 2)/4 := hprod u
    linear_combination 4 * B.radius z y * hpr

/-- One constant works simultaneously for all angular labels and for
every compatible strip approaching this end. -/
theorem readings (B : A.Atlas) (hn : A.IsNull) :
    ∃ M ≥ 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ {S : ScreenMetric} {W : Base → V3} {e p : Base → ℝ} {a : ℝ},
      Compatible B z a S W e p →
      Readings A.L M z (aspect A) (compactTrace B z) (timelikeTrace B z) S W p := by
  obtain ⟨Y,hm⟩ := B.measurements hn
  refine ⟨max Y.C ‖A.boundaryTT‖,Y.hC.trans (le_max_left _ _),?_⟩
  filter_upwards [Ioo_mem_nhdsGT Y.hz₀,hm.cuts,eventually_collar.mp (Data.divZ_eq hn),
    eventually_collar.mp A.expansion_product] with z hz hy hd hp
  exact fun {_ _ _ _ _} h => readings_of_match hm hz hy hd hp h

lemma energy (A : Data) : chargeE A.L (aspect A) = A.boundaryEnergy := by
  rw [Data.boundaryEnergy,integral_skyMeasure
    (f := fun x => A.Htt (pt x)) A.boundaryTT.continuous.aestronglyMeasurable]
  rfl

lemma dipole (A : Data) : chargeD A.L (aspect A) = A.boundaryDipole := by
  rw [Data.boundaryDipole,integral_skyMeasure
    (f := fun x => A.Htt (pt x) • (x:Fit.E3))
    (A.boundaryTT.continuous.smul continuous_subtype_val).aestronglyMeasurable]
  rfl

/-- Full measured AdS inequality, directly from the local metric and
the regular finite strips with the three endpoint identifications. -/
theorem geometric_boundary (hn : A.IsNull) (ha : 0 < a)
    {S : ℝ → ScreenMetric} {W : ℝ → Base → V3} {e p : ℝ → Base → ℝ}
    (hc : ∀ᶠ z in 𝓝[>] (0:ℝ), Compatible B z a (S z) (W z) (e z) (p z)) :
    Integrable (aspect A) skyProb ∧ Integrable (fun w => aspect A w • dir w) skyProb ∧
    ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a ^ 2) ≤ A.boundaryEnergy ∧
    ∀ τ, atCoefficient A.L (aspect A) (fun z => observable (S z) (W z) (p z) A.L τ) := by
  obtain ⟨M,hM,hm⟩ := readings B hn
  rw [← energy,← dipole,show mν A.nu a = (a+a^3/A.L^2)/2 by unfold mν Data.nu; ring]
  refine boundary (compactTrace B) (timelikeTrace B) S W e p A.length ha hM (aspect_cont A) ?_
  filter_upwards [hc,hm] with z h H
  have h' := H h
  obtain ⟨hw,he,hp,hd,h₀,hx,hA,_⟩ := h
  exact ⟨hw,he,hp,hd,h₀,hx,hA,h'⟩

end LastCut

end NullPenrose.Uniformization.FG
end
