module

public import NullPenrose.Uniformization.SobolevCurvature
public import NullPenrose.Uniformization.SobolevShear

/-!
# A classical luminosity cut in the weak angular formulation

The only angular data are the metric, its radial derivative, a
tangential connection form and the scalar aspect. The curvature,
connection divergence, squared norm and shear divergence are computed
from these data. We obtain the weak identities, then the full and
projected estimates in the same Banach norm as the uniformization.
-/

@[expose] public section

set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Ambient

noncomputable section

open MeasureTheory Filter Topology
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Sobolev

variable {α : Exponent} [S : FunctionScale α]
variable {D : Gradient} {A B : M} {G L : Two} {W : One} {z : Sph → ℝ}

/-- Angular terms computed using the same metric on a luminosity section. -/
def angularData (hD : ClassicalGradient D) (h : Extends 2 A G)
    (ha : Covariant A) (hu : UnitArea A) (hs : ‖A-round‖ ≤ 1/24)
    (hw : TangentForm W) (hz : Integrable z skyMeasure) : AngularData where
  z := z
  k x := gauss (G-sphere) x - 1
  div := divergence G W
  sq x := dualSquare A x (vector W x)
  hz := hz
  hk := gauss_defect_integrable hD (h.sub extends_sphere) (perturbation ha)
  hd := integrable_of_cont (divergence_cont hD h ha hu hw)
  hs := integrable_of_cont (square_cont A hw)
  hs_nonneg := square_nonneg hs hw

/-- No weak geometric identities are needed as hypotheses. -/
theorem classical_section (hD : ClassicalGradient D) (h : Extends 2 A G)
    (ha : Covariant A) (hu : UnitArea A) (hs : ‖A-round‖ ≤ 1/24)
    (hL : Extends 1 B L) (hb : Covariant B) (hw : TangentForm W)
    (hz : Integrable z skyMeasure) :
    Section D A B (asForm hw.cont) (asForm (shearDiv_cont h hL))
      (angularData hD h ha hu hs hw hz) := by
  refine ⟨ha, hu, hw.tangent, weak_curvature_formula hD ha (h.sub extends_sphere),
    weak_divergence hD h ha hu hw, ?_, shear_divergence hD h ha hL hb⟩
  filter_upwards [asForm_ae hw.cont] with x hx
  rw [hx]
  rfl

theorem classical_estimates (hD : ClassicalGradient D) (h : Extends 2 A G)
    (ha : Covariant A) (hu : UnitArea A) (hs : ‖A-round‖ ≤ 1/24)
    (hw : TangentForm W) (hz : Integrable z skyMeasure) :
    (angularData hD h ha hu hs hw hz).Estimates D.sectionCost ‖A-round‖ ‖asForm hw.cont‖
      ‖density hz‖ ‖Bondi.P (asForm hw.cont)‖ :=
  (classical_section hD h ha hu hs h.at_one ha hw hz).estimates hs

theorem classical_shear_estimates (hD : ClassicalGradient D)
    {g : ℝ → M} {t : ℝ} (hd : HasDerivAt g B t)
    (hc : ∀ᶠ r in 𝓝 t, Covariant (g r)) (hu : ∀ᶠ r in 𝓝 t, UnitArea (g r))
    (hs : ‖g t - round‖ ≤ 1/24) (h : Extends 2 (g t) G) (hL : Extends 1 B L) :
    ‖asForm (shearDiv_cont h hL)‖ ≤ D.sectionCost * ‖B‖ ∧
      ‖Bondi.P (asForm (shearDiv_cont h hL))‖ ≤
        D.sectionCost * (‖g t-round‖ * ‖B‖) := by
  have hb := covariant_deriv hd hc
  have hy := shear_divergence hD h hc.self_of_nhds hL hb
  exact ⟨(hy.norm hs hb).trans (mul_le_mul_of_nonneg_right D.shearCost_le (norm_nonneg _)),
    (hy.projected hs hd hc hu).trans (mul_le_mul_of_nonneg_right D.shearCost_le
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))⟩

end

end NullPenrose.Uniformization.Bondi.Ambient