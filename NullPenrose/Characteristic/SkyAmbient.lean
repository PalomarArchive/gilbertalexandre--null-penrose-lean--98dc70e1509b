module

public import NullPenrose.Characteristic.SkyPrice
public import NullPenrose.Characteristic.BoostContinuous

/-!
# Continuous generator densities in ambient coordinates

The angular cost does not depend on the choice of the polar axes.
Its continuous representative allows a change of variables even when
the chosen angular representatives are discontinuous at a pole.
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

open Observer FittedMomentumCone

namespace Physical

variable (S : Physical)

def ambientOuter (x : V3) : ℝ :=
  let W := tproj x (S.outerTrace x)
  let g := tgrad S.u x
  (S.capRadius x * (W ⬝ᵥ W) - W ⬝ᵥ g + g ⬝ᵥ g / S.capRadius x) / 3

def ambientPrice (x : V3) : ℝ :=
  S.u x + S.q (0,x) * S.p x +
    ((∫ s in (0:ℝ)..S.T x, S.density S.W.uncurry S.e.uncurry (s,x)) + S.ambientOuter x)

def volumeDensity (x : V3) : ℝ :=
  (S.T x + S.u x)^3 - 3 * ∫ s in (0:ℝ)..S.T x, S.q (s,x)

def generator (ν : ℝ) (x : V3) : ℝ := S.ambientPrice x + ν * S.volumeDensity x

lemma outer_cont : Continuous S.ambientOuter := by
  have hw := (contDiff_tproj (contDiff_id (n := 1)) S.trace_C1).continuous
  have hg := (contDiff_tgrad S.delay).continuous
  have hr := S.cap_C2.continuous
  exact (((hr.mul (hw.dotProduct hw)).sub (hw.dotProduct hg)).add
    ((hg.dotProduct hg).div hr (fun x => (S.cap_pos x).ne'))).div_const _

lemma interval_cont {F : Base → ℝ} (hF : Continuous F) :
    Continuous (fun x => ∫ s in (0:ℝ)..S.T x, F (s,x)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x s => F (s,x)) (hF.comp continuous_swap) S.time.continuous

lemma price_cont : Continuous S.ambientPrice :=
  (S.delay.continuous.add ((S.q_C2.continuous.comp
    (continuous_const.prodMk continuous_id)).mul S.hpc)).add
    ((S.interval_cont (S.density_cont S.hW.continuous S.he)).add S.outer_cont)

lemma volume_cont : Continuous S.volumeDensity :=
  ((S.time.continuous.add S.delay.continuous).pow 3).sub
    (continuous_const.mul (S.interval_cont S.q_C2.continuous))

lemma generator_cont (ν : ℝ) : Continuous (S.generator ν) :=
  S.price_cont.add (continuous_const.mul S.volume_cont)

variable (ω : ℝ × ℝ)

lemma ambient_outer_eq : S.ambientOuter (n ω) = S.outerCost ω := by
  have hu := n_unit ω
  have h : Frame (axes ω 0) (axes ω 1) (n ω) := axes_frame ω
  dsimp only [ambientOuter]
  rw [S.cap_eq hu, Observer.outer_eq, Observer.tail_dot,
    Tilt.project_dot h (tproj_tangent hu _), Tilt.project_dot h (tproj_tangent hu _),
    Tilt.project_dot h (tgrad_tan _ _ hu), project_tangent h]

lemma ambient_price_eq : S.ambientPrice (n ω) = S.rayEnergy ω := by
  have hf : (∫ s in (0:ℝ)..S.T (n ω), S.density S.W.uncurry S.e.uncurry (s,n ω)) =
      (∫ s in (0:ℝ)..(S.X ω).T, S.cost ω s) := by
    change (∫ s in (0:ℝ)..S.T (nVec ω.1 ω.2), _) = _
    rw [← S.graph]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (S.X ω).hT.le]
    exact fun _ hs => (S.cost_ambient ω hs).symm
  rw [ambientPrice, hf, S.ambient_outer_eq, rayEnergy, flatPrice, S.radius]
  unfold n
  rw [S.q_eq ω ⟨le_rfl, (S.X ω).hT.le⟩]

lemma datum_price (ν : ℝ) :
    (datum S.fitted_smooth ν).RHS ω.1 ω.2 = S.rayEnergy ω := by
  rw [(observed S.fitted_smooth ν).price ω]
  change (S.X ω).u + ((S.comparison S.solution.trial).ray ω).X.r 0 ^ 2 *
    S.p (nVec ω.1 ω.2) + S.fields.flatRay (S.comparison S.solution.trial) ω = _
  rw [S.comparison_radius, S.price_eq]
  rfl

lemma datum_volume (ν : ℝ) :
    (datum S.fitted_smooth ν).COS ω.1 ω.2 = S.volumeDensity (n ω) := by
  rw [volume_eq S.fitted_smooth ν, S.fitted.R_eq]
  unfold volumeDensity n
  change _ - 3 * (∫ s in (0:ℝ)..S.T (nVec ω.1 ω.2), S.fitted.r (s,nVec ω.1 ω.2)^2) = _
  simp_rw [S.fitted.r_sq]
  rfl

lemma generator_eq (ν : ℝ) :
    S.fitted.measured ν ω.1 ω.2 =
      S.generator ν (n ω) + divS S.fitted.residual ω.1 ω.2 := by
  rw [measured_decomposition S.fitted_smooth, S.datum_price ω, S.datum_volume ω,
    generator, S.ambient_price_eq]

theorem fixed_generator (ν : ℝ) :
    S.fitted.fixedEnergy ν = (∫ ω, S.generator ν (n ω) ∂skyProb) / 2 := by
  have h₁ := integrable_skyProb ((S.generator_cont ν).comp continuous_nVec).continuousOn
  change Integrable (fun ω : ℝ × ℝ => S.generator ν (nVec ω.1 ω.2)) skyProb at h₁
  have h₂ := integrable_skyProb (continuous_divS (residual_C1 S.fitted_smooth)).continuousOn
  have h₀ := integral_divS_skyProb (residual_C1 S.fitted_smooth)
    (residual_tan S.fitted_smooth)
  rw [fixedEnergy]
  congr 1
  change _ = ∫ ω : ℝ × ℝ, S.generator ν (nVec ω.1 ω.2) ∂skyProb
  rw [← add_zero (∫ _, S.generator _ _ ∂skyProb), ← h₀, ← integral_add h₁ h₂]
  exact integral_congr_ae (Eventually.of_forall fun ω => S.generator_eq ω ν)

lemma area_eq :
    S.aC = Real.sqrt (∫ ω, S.q (0,n ω) ∂skyProb) := by
  rw [aC]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    (S.q_eq ω ⟨le_rfl,(S.X ω).hT.le⟩).symm)

end Physical

end

end NullPenrose.ShearedFit
