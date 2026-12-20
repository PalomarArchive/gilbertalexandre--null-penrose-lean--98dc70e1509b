module

public import NullPenrose.Characteristic.MaxwellTransport

/-!
# Signed electric and magnetic fluxes on the observed cut

The graph uses its own physical normals and orthonormal angular
axes. The electric charge is unchanged. The magnetic charge is
multiplied by the orientation sign of the new sky.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

namespace Sky

variable {G : Geometry} (S : Sky G)

open EM

def angularField (W : TwoForm) (θ φ : ℝ) :=
  let x := nVec θ φ
  W.F (S.cut x) (S.unitVector x (eθ θ φ)) (S.unitVector x (eφ θ φ))

def terminalElectric (W : TwoForm) :=
  ∫ ω : ℝ × ℝ, S.R (nVec ω.1 ω.2) ^ 2 * S.component W ω.1 ω.2 ∂skyProb

def terminalMagnetic (W : TwoForm) :=
  ∫ ω : ℝ × ℝ, S.R (nVec ω.1 ω.2) ^ 2 * S.angularField W ω.1 ω.2 ∂skyProb

theorem electric_trace (W : TwoForm) (hc : S.normalized.S.NullConvergence) {x : V3}
    (hx : x ∈ S2) :
    let F := S.field W
    S.normalized.S.fieldTrace F.p (S.normalized.S.rawJ F.t) x = S.R x ^ 2 * S.normalField W x := by
  have he := S.normalized.end_electric hx (W.pull S.input.map) hc
  change _ = S.R x ^ 2 * (W.pull S.input.map).F (S.target x) ell
    ((S.normalized.data hc).graphNormal x) at he
  rw [W.pull_eq,S.target_eq,S.push_ell hx,S.push_normal hc hx] at he
  exact he

variable {W U : TwoForm} (hs : SourceFree W U G.M G.T)
include hs

theorem electric_conserved (hc : S.normalized.S.NullConvergence) :
    S.terminalElectric W = electricFlux G.M W := by
  have hh : Paired (W.pull S.input.map) (U.pull S.input.map)
      S.normalized.M S.normalized.S.T := paired_input S.input hs.paired
  refine Eq.trans ?_ (hh.electric_integral.trans (S.electric_mean W))
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    (S.electric_trace W hc (nVec_dot_self ω.1 ω.2)).symm)

lemma magnetic_conserved :
    S.terminalMagnetic W = S.normalized.S.fluxMean (S.field W).b := by
  have hh : Paired (W.pull S.input.map) (U.pull S.input.map)
      S.normalized.M S.normalized.S.T := paired_input S.input hs.paired
  refine Eq.trans ?_ (magnetic_integral (C := S.normalized) (W := W.pull S.input.map)
    (fun z hz => (hh z hz).faraday))
  exact integral_congr_ae (Eventually.of_forall fun ω => (S.graphFlux W ω.1 ω.2).symm)

theorem charge_conserved (hc : S.normalized.S.NullConvergence) :
    Real.sqrt (S.terminalElectric W ^ 2 + S.terminalMagnetic W ^ 2) = initialCharge G.M W := by
  rw [S.electric_conserved hs hc,S.magnetic_conserved hs,S.magnetic_mean]
  rfl

theorem magnetic_sign :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ (∀ ω, S.signed ω = σ * S.jac (skyPt ω)) ∧
      S.terminalMagnetic W = σ * magneticFlux W := by
  obtain ⟨σ,hσ,he⟩ := S.orientation
  refine ⟨σ,hσ,he,?_⟩
  have h : Continuous (fun x => W.density (0,pt x)) :=
    W.density_C2.continuous.comp (continuous_const.prodMk continuous_pt)
  rw [S.magnetic_conserved hs,S.mean_zero,magneticFlux,S.initial_integral h,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  dsimp only
  rw [S.magnetic_zero W ω,he,mul_assoc]

omit hs in
lemma angularField_cont (V : TwoForm) : C2 (S.angularField V) := by
  have hv {u : ℝ × ℝ → V3} (hu : Continuous u) :
      Continuous (fun ω : ℝ × ℝ => S.unitVector (nVec ω.1 ω.2) (u ω)) := by
    exact ((S.R_C5.continuous.comp continuous_nVec).inv₀
      (fun _ => (S.R_pos _).ne')).smul (((S.k_C1.continuous.comp continuous_nVec).dotProduct
        hu).prodMk (continuous_const.prodMk ((S.angular_C5.continuous.comp
          continuous_nVec).clm_apply hu)))
  exact ((V.smooth.continuous.comp (S.cut_C6.continuous.comp continuous_nVec)).clm_apply
    (hv continuous_eθ)).clm_apply (hv continuous_eφ)

omit hs in
lemma terminal_integrable (V : TwoForm) :
    Integrable (fun ω : ℝ × ℝ => S.R (nVec ω.1 ω.2)^2 * S.component V ω.1 ω.2) skyProb ∧
    Integrable (fun ω : ℝ × ℝ => S.R (nVec ω.1 ω.2)^2 * S.angularField V ω.1 ω.2) skyProb := by
  have hr := (S.R_C5.continuous.comp continuous_nVec).pow 2
  exact ⟨integrable_skyProb (hr.mul (S.component_cont V)).continuousOn,
    integrable_skyProb (hr.mul (S.angularField_cont V)).continuousOn⟩

lemma normal_magnetic_square (θ φ : ℝ) :
    S.component U θ φ ^ 2 = S.angularField W θ φ ^ 2 := by
  have hx := S.sky (nVec_dot_self θ φ)
  obtain ⟨σ,hh⟩ := (hs.hodge _ (show (G.T (S.φ (nVec θ φ)),S.φ (nVec θ φ)) ∈ tube G.T from
    ⟨hx,(G.frame.pos _ hx).le,le_rfl⟩)).complement (S.cutFrame_valid (frameS θ φ))
  have he : S.component U θ φ = σ * S.angularField W θ φ := hh.ln
  rw [he,mul_pow,hh.unit,one_mul]

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
