module

public import NullPenrose.Characteristic.SpinCut

/-!
# Observations made directly on the spacetime collar

The area density is the square root of the determinant of the restricted
metric. The graph quantities use the angular trace of the second form,
the scaled normal connection, and the curvature of the graph metric
computed in its direct product with a flat null plane.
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

open Collar (cutDir)
open FiniteInequality

namespace Data

variable (D : Data)

def screenMatrix (ω : ℝ × ℝ) (s : ℝ) : M2 := Matrix.of fun i j =>
  D.metric (atH (s,nVec ω.1 ω.2)) (horizontal (axes ω i)) (horizontal (axes ω j))

def aC := Real.sqrt (∫ ω, Real.sqrt (D.screenMatrix ω 0).det ∂skyProb)

lemma screen_matrix (ω : ℝ × ℝ) (s : ℝ) :
    D.screenMatrix ω s = (skyBlock D.Q ω s)ᵀ * skyBlock D.Q ω s := by
  rw [← D.frame_block]
  have ht : PlaneMap (nVec ω.1 ω.2) (D.frameE (s,nVec ω.1 ω.2)) :=
    D.frameE_plane (z := (s,nVec ω.1 ω.2)) (nVec_dot_self _ _)
  ext i j
  rw [screenMatrix, Matrix.of_apply, D.metric_origin, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [horizontal, (axes_frame ω).dot_eq (D.frameE _ _) (D.frameE _ _), ht.tangent,
    skyBlock, block, Matrix.of_apply, Matrix.transpose_apply]
  ring

lemma area_density (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec ω.1 ω.2))) :
    Real.sqrt (D.screenMatrix ω s).det = (skyBlock D.Q ω s).det := by
  rw [D.screen_matrix, Matrix.det_mul, Matrix.det_transpose]
  exact Real.sqrt_mul_self (D.orientation ω s hs).le

def scaledRuling (x a : V3) : Spin :=
  fderiv ℝ D.R x a • ell + D.R x • D.connection (D.graph x) (cutDir D.T x a) ell

lemma scaled_connection {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) :
    D.Z x ⬝ᵥ a = -flat (D.scaledRuling x a) ((1 / D.R x) • D.N x) := by
  rw [Z, add_dotProduct, D.graphW_eq hx, D.normal_lift hx, D.radius_eq hx,
    smul_dotProduct, smul_eq_mul, tgrad_dot_tan ha]
  simp only [Collar.Fields.flat, scaledRuling, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, ell, N, zero_dotProduct]
  field_simp [(D.hR _ hx).ne']
  ring

def productMetric : Collar.Fields where
  L z := Real.log (D.radius z.2)
  W _ := 0
  p _ := 0
  hL := (D.radius_C2.log (fun x => (D.radius_pos x).ne')).comp contDiff_snd
  hW := contDiff_const
  hp := contDiff_const
  tangent := by simp

def graphGauss (θ φ : ℝ) := D.productMetric.cutGauss D.time θ φ

lemma product_radius (x : V3) : D.productMetric.cutRadius D.T x = D.radius x :=
  Real.exp_log (D.radius_pos _)

lemma product_screen {x : V3} (hx : x ∈ S2) {a b : V3} (ha : a ⬝ᵥ x = 0)
    (hb : b ⬝ᵥ x = 0) :
    (D.productMetric.onCut D.time).metric (atH (0,x)) (horizontal a) (horizontal b) =
      D.metric (atH (D.graph x)) (cutDir D.T x a) (cutDir D.T x b) := by
  rw [D.productMetric.onCut_metric D.time, D.productMetric.induced_metric, D.induced hx ha hb]
  change D.productMetric.cutRadius D.T x ^ 2 * _ = _
  rw [D.product_radius, D.radius_eq hx]

lemma graphGauss_eq (θ φ : ℝ) :
    D.graphGauss θ φ =
      (1 - lapS (fun x => Real.log (D.radius x)) θ φ) / D.radius (nVec θ φ) ^ 2 := by
  rw [graphGauss, D.productMetric.cutGauss_eq D.time, D.product_radius]
  rfl

/-- Twice the measured mass density, in the terminal uniformization. -/
def measured (ν θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  let r := D.R x
  r ^ 3 * D.graphGauss θ φ + r ^ 2 * D.graphExpansion θ φ +
    r * divS D.Z θ φ + r * (D.Z x ⬝ᵥ D.Z x) / 3 + ν * r ^ 3

def meanEnergy (ν : ℝ) := (∫ ω, D.measured ν ω.1 ω.2 ∂skyProb) / 2

def dipole (ν : ℝ) := SkyMomentum.dipole (D.measured ν)

lemma area_integrable :
    Integrable (fun ω => Real.sqrt (D.screenMatrix ω 0).det) skyProb := by
  have he : (fun ω => Real.sqrt (D.screenMatrix ω 0).det) =
      fun ω => D.volume (0,nVec ω.1 ω.2) := by
    funext ω
    have hs : (0:ℝ) ∈ Icc 0 (D.T (nVec ω.1 ω.2)) := ⟨le_rfl,(D.hT _ (nVec_dot_self _ _)).le⟩
    have hg : E (D.polar.X ω) 0 = skyBlock D.Q ω 0 := (D.pencil ω).ray_M hs.2
    rw [D.area_density ω hs, D.volume_eq ω hs, ← hg, det_E]
  rw [he]
  exact integrable_skyProb
    (D.volume_C2.continuous.comp (continuous_const.prodMk continuous_nVec)).continuousOn

namespace Admissible

variable {D} {ν : ℝ} (h : D.Admissible ν)

lemma area : h.physical.aC = D.aC := by
  rw [physical, h.sheet.physical_area, FiniteSheet.aC, aC]
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun ω =>
    (D.area_density ω ⟨le_rfl,(D.hT _ (nVec_dot_self _ _)).le⟩).symm))

lemma gauss (θ φ : ℝ) : h.physical.fitted.Kg θ φ = D.graphGauss θ φ := by
  rw [h.physical.fitted_smooth.Kg_eq, D.graphGauss_eq]
  rfl

lemma measured_eq : h.physical.fitted.measured ν = D.measured ν := by
  funext θ φ
  have hr : h.physical.fitted.R (nVec θ φ) = D.R (nVec θ φ) :=
    D.radius_eq (nVec_dot_self _ _)
  have hd := divS_congr_S2 (FittedMomentumCone.Z_C1 h.physical.fitted_smooth)
    D.Z_C1 h.Z_eq θ φ
  dsimp only [FittedMomentumCone.measured, measured]
  rw [hr, h.gauss, h.pg_eq, h.Z_eq, hd]

lemma mean : h.physical.fitted.fixedEnergy ν = D.meanEnergy ν := by
  rw [FittedMomentumCone.fixedEnergy, h.measured_eq]
  rfl

lemma dipole_eq : h.physical.dipole ν = D.dipole ν := by
  rw [Physical.dipole, h.measured_eq]
  rfl

include h

lemma measured_cont : C2 (D.measured ν) := by
  rw [← h.measured_eq]
  exact FittedMomentumCone.measured_cont h.physical.fitted_smooth ν

lemma aC_pos : 0 < D.aC := h.area ▸ h.physical.aC_pos

theorem energy_integrable :
    Integrable (fun ω : ℝ × ℝ => D.measured ν ω.1 ω.2) skyProb :=
  integrable_skyProb h.measured_cont.continuousOn

theorem dipole_integrable :
    Integrable (fun ω : ℝ × ℝ => D.measured ν ω.1 ω.2 •
      (WithLp.toLp 2 (nVec ω.1 ω.2) : FiniteInequality.E3)) skyProb :=
  SkyMomentum.int_dipole h.measured_cont

theorem pair_integrable (v : V3) (t : ℝ) :
    Integrable (fun ω : ℝ × ℝ => Boost.fac v t (nVec ω.1 ω.2) *
      D.measured ν ω.1 ω.2) skyProb :=
  SkyMomentum.int_pair h.measured_cont v t

theorem boosted (hν : 0 ≤ ν) (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    2 * mν ν D.aC ≤ SkyMomentum.pair v t (D.measured ν) := by
  rw [← h.measured_eq, ← h.area]
  exact h.physical.boosted_bound hν v hv t

theorem future_timelike (hν : 0 ≤ ν) : ‖D.dipole ν‖ < D.meanEnergy ν := by
  rw [← h.dipole_eq, ← h.mean]
  exact h.physical.future_timelike hν

/-- Invariant finite inequality, now with both cuts measured in the
Lorentzian collar. -/
theorem penrose (hν : 0 ≤ ν) :
    Real.sqrt (‖D.dipole ν‖ ^ 2 + mν ν D.aC ^ 2) ≤ D.meanEnergy ν := by
  rw [← h.dipole_eq, ← h.area, ← h.mean]
  exact h.physical.thm_invariant hν

theorem rigidity (hν : 0 ≤ ν) :
    D.meanEnergy ν = Real.sqrt (‖D.dipole ν‖ ^ 2 + mν ν D.aC ^ 2) ↔
      ∃ O : Observer, (O.physical h.physical).SchwarzschildData ν := by
  rw [← h.dipole_eq, ← h.area, ← h.mean]
  exact h.physical.thm_invariant_eq hν

end Admissible

end Data

end Horizon

end

end NullPenrose.ShearedFit
