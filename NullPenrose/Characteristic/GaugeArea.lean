module

public import NullPenrose.Characteristic.GaugeMeasure
public import NullPenrose.Uniformization.FGLabelMetric

/-!
# Invariance of the initial area radius

The initial metric is evaluated in the original spacetime coordinates.
Its pullback acquires the absolute angular Jacobian, which cancels
under integration against the normalized sphere measure.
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

open NullPenrose.SphereGreenOperator (skyMeasure)
open NullPenrose.Uniformization.Bondi.AngularMeasure (triple_square)
open NullPenrose.Uniformization.FG.Rest.Geometry (gramDet gramDet_cont det_tangent)

namespace Geometry

variable (G : Geometry)

def initial (x : V3) := induced horizontal ⟨horizontal_add,fun r v => horizontal_smul v r⟩
  (G.M.g (atH (0,x)))

lemma initial_C6 : ContDiff ℝ 6 G.initial :=
  induced_smooth (fun _ => horizontal)
    (fun _ => ⟨horizontal_add,fun r v => horizontal_smul v r⟩)
    (fun _ => contDiff_const) (G.smooth.comp (atH_smooth.comp (contDiff_const.prodMk contDiff_id)))

lemma initial_eq (x v u : V3) :
    G.initial x v ⬝ᵥ u = G.M.g (atH (0,x)) (horizontal u) (horizontal v) := induced_pair ..

def density (x : Sph) := Real.sqrt (gramDet x (G.initial (pt x)))

lemma density_cont : Continuous G.density :=
  (gramDet_cont.comp (continuous_id.prodMk (G.initial_C6.continuous.comp continuous_pt))).sqrt

lemma density_pos (x : Sph) : 0 < G.density x := by
  obtain ⟨u,v,h⟩ := NullPenrose.Uniformization.CK.frame_at (pt_dot_self x)
  have hf : Frame (![u,v] 0) (![u,v] 1) (pt x) := h
  rw [density,Real.sqrt_pos,gramDet,det_block hf]
  refine (Sky.positive_block hf ?_).1
  intro v hv hn
  rw [G.initial_eq]
  exact G.spacelike (0,pt x) ⟨h.hxx,le_rfl,(G.frame.pos _ h.hxx).le⟩ _ hv hn

def aC := Real.sqrt (∫ x, G.density x ∂skyMeasure)

lemma density_integrable : Integrable G.density skyMeasure :=
  G.density_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Geometry

namespace Sky

variable {G : Geometry} (S : Sky G)

def pushed (ω : ℝ × ℝ) (i : Fin 2) := S.angular (nVec ω.1 ω.2) (axes ω i)

lemma pushed_tan (ω : ℝ × ℝ) (i : Fin 2) :
    S.pushed ω i ⬝ᵥ pt (S.homeo (skyPt ω)) = 0 :=
  S.angular_tan (nVec_dot_self _ _) (Screen.tangent (axes_frame ω) i)

lemma initial_block (ω : ℝ × ℝ) :
    skyBlock S.normalized.S.q ω 0 =
      block (S.pushed ω) (G.initial (pt (S.homeo (skyPt ω)))) := by
  change block (axes ω) (S.screenData.screen.q (0,nVec ω.1 ω.2)) = _
  rw [S.screenData.initial]
  ext i j
  exact (S.q_pair _ _ _).trans (G.initial_eq ..).symm

lemma initial_det (ω : ℝ × ℝ) :
    (skyBlock S.normalized.S.q ω 0).det =
      S.jac (skyPt ω)^2 * gramDet (S.homeo (skyPt ω)) (G.initial (pt (S.homeo (skyPt ω)))) := by
  rw [S.initial_block,det_tangent _ _ _ (S.pushed_tan ω),
    triple_square (pt_dot_self _) ((dotProduct_comm ..).trans (S.pushed_tan ω 0))
      ((dotProduct_comm ..).trans (S.pushed_tan ω 1)),← S.jac_sq (skyPt ω) (axes_frame ω)]
  rfl

lemma initial_density (ω : ℝ × ℝ) :
    Real.sqrt (skyBlock S.normalized.S.q ω 0).det =
      S.jac (skyPt ω) * G.density (S.homeo (skyPt ω)) := by
  rw [S.initial_det,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (show 0 ≤ S.jac (skyPt ω)
    from Real.sqrt_nonneg _)]
  rfl

theorem area : S.normalized.S.aC = G.aC := by
  have ht : Continuous (fun x => S.jac x • G.density (S.homeo x)) :=
    S.jac_cont.smul (G.density_cont.comp S.homeo.continuous)
  rw [ScreenMetric.aC,Geometry.aC,S.integral G.density_cont,skyMeasure,
    integral_map continuous_skyPt.measurable.aemeasurable ht.aestronglyMeasurable]
  simp only [S.initial_density,smul_eq_mul]

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
