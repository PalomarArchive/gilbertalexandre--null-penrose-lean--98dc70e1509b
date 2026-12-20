module

public import NullPenrose.Uniformization.SobolevBondi
public import NullPenrose.Uniformization.BondiIdentification

/-!
# Bondi–Sachs moments from scalar coefficient profiles

Use the pointwise chart equations before any angular projection.
Smoothness of the profiles supplies the strong derivatives and weak
identities in the same spaces as the luminosity evolution.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


open Sobolev (tangentD roundDiv roundDiv_cont)

/-- Profiles of the lapse, angular shift and mass coefficient on
the null sheet. -/
structure Sachs where
  Q : Coeff
  U : Form
  V : Coeff

namespace Sachs

variable (B : Sachs) (X : Fields)

def mass (r : ℝ) (x : Sph) := (r - B.V.atPoint r x) / 2

def moments (r : ℝ) :=
  integralCharge (fun _ => 1) (fun x => (x:Fit.E3)) (fun x => r - B.V.atPoint r x)

/-- Normalized inertial frame, using only convergence in L¹. -/
structure Normalized : Prop where
  lapse : Tendsto (fun r => ∫ x, ‖B.Q.atPoint r x - 1‖ ∂skyMeasure) atTop (𝓝 0)
  shift : Tendsto (fun r => ∫ x, ‖vector (B.U.atRadius r) x‖ ∂skyMeasure) atTop (𝓝 0)

/-- Values of the lapse derivative, shift derivative and transverse
expansion read from the metric in Bondi–Sachs coordinates. -/
structure Coordinates (a : ℝ) : Prop where
  tangent : ∀ r > a, ∀ x : Sph, ∑ i, pt x i * (B.U i).atPoint r x = 0
  lapse : ∀ r > a, ∀ x, B.Q.dot.atPoint r x = X.kappa r (pt x) * B.Q.atPoint r x
  shift : ∀ r > a, ∀ x i, r ^ 2 *
    (∑ j, (X.g j i).atPoint r x * (B.U.dot j).atPoint r x) =
      2 * B.Q.atPoint r x * (X.w i).atPoint r x - tangentD i (B.Q.atRadius r) (pt x)
  expansion : ∀ r > a, ∀ x, B.Q.atPoint r x * X.pressure.atPoint r x =
    roundDiv (B.U.atRadius r) x - B.V.atPoint r x / r ^ 2

def data (p : Ex) : @SachsData (Sobolev.alpha p) (Sobolev.scale p) := by
  let s := Sobolev.scale p
  exact ⟨B.Q.scalar p,B.U.sky,B.U.dot.sky,fun r => roundDiv (B.U.atRadius r),
    B.V.atPoint,X.pressure.atPoint,
    fun r => integrable_of_cont (roundDiv_cont (B.U.regular r)),B.V.integrable⟩

lemma data_moments (p : Ex) (r : ℝ) :
    let _s := Sobolev.scale p
    B.moments r = (B.data X p).moments r := by
  let s := Sobolev.scale p
  exact integralCharge_eq ((B.data X p).moments_charge r)

variable {X B} {a r R : ℝ} {p : Ex}

lemma energy_eq (s : X.Solves p a)
    (hR : a < R) (hs : ∀ t ≥ R, ‖X.g.sky p t - sphereAt p‖ ≤ 1/24)
    {P : ℝ × Fit.E3} (hP : Tendsto X.normalized atTop (𝓝 P)) :
    let _s := Sobolev.scale p
    let Y := X.endData p (s.cuts hR hs)
    P = (Y.energy,Y.dipole) := by
  let s' := Sobolev.scale p
  refine tendsto_nhds_unique hP ((s.evolution hR hs).normalized_tendsto.congr' ?_)
  filter_upwards [eventually_ge_atTop R] with r hr
  exact (X.normalized_eq (F := s.cuts hR hs) p (s.represents_cuts hR hs hr)).symm

namespace Coordinates

variable (h : B.Coordinates X a)

include h

lemma regular (hr : a < r) : TangentForm (B.U.atRadius r) :=
  ⟨B.U.regular r,h.tangent r hr⟩

lemma regular_dot (hr : a < r) : TangentForm (B.U.dot.atRadius r) := by
  refine ⟨B.U.dot.regular r,fun x => ?_⟩
  have he : (fun t => ∑ i, pt x i * (B.U i).atPoint t x) =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact h.tangent t ht x
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((B.U i).point_deriv r x).const_mul (pt x i)).unique
      ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq he)

lemma weak_divergence (p : Ex) (hr : a < r) :
    let _s := Sobolev.scale p
    WeakDivergence (Sobolev.bondiGradient p) round (B.U.sky r)
      (density ((B.data X p).integrable_div r)) := by
  let s := Sobolev.scale p
  dsimp only
  intro f
  rw [density_apply]
  change (∫ x, f x * roundDiv (B.U.atRadius r) x ∂skyMeasure) = _
  rw [(classical_sobolev p).parts f _ (B.U.regular r) (h.regular hr).normal]
  congr 1
  apply integral_congr_ae
  filter_upwards [B.U.sky_ae r, (Sobolev.bondiGradient p).tangent f] with x hx ht
  have hd := dualPair_error round ht (B.U.sky r x)
  simp only [sub_self,norm_zero,mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at hd
  rw [hd,hx,inner_eq_coordinates]
  rfl

lemma metric (p : Ex) (hr : a < r) :
    let _s := Sobolev.scale p
    ShiftEquation (Sobolev.bondiGradient p) r (X.g.sky p r) (B.Q.scalar p r)
      (X.w.sky r) (B.U.dot.sky r) := by
  let s := Sobolev.scale p
  have hg : ∀ᵐ x ∂skyMeasure, ∀ i, (Sobolev.bondiGradient p).op (B.Q.scalar p r) x i =
      tangentD i (B.Q.atRadius r) (pt x) := by
    exact ae_all_iff.mpr fun i => (classical_sobolev p).trace _ i _
      ((B.Q.regular r).of_le (by simp)) (B.Q.scalar_value p r)
  refine ⟨(h.regular_dot hr).tangent, ?_⟩
  filter_upwards [B.U.dot.sky_ae r,X.w.sky_ae r,hg] with x hu hw hd
  funext i
  rw [hu,hw,Pi.smul_apply,mat_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  simp only [← (X.g.sky_extends p r).eq]
  change r ^ 2 * (∑ j, (X.g j i).atPoint r x * (B.U.dot j).atPoint r x) =
    2 * Sobolev.values (B.Q.scalar p r) x * (X.w i).atPoint r x -
      (Sobolev.bondiGradient p).op (B.Q.scalar p r) x i
  rw [B.Q.scalar_value, hd]
  exact h.shift r hr x i

theorem chart (hn : B.Normalized) (s : X.Solves p a)
    (hR : a < R) (hs : ∀ t ≥ R, ‖X.g.sky p t - sphereAt p‖ ≤ 1/24) :
    let _s := Sobolev.scale p
    (B.data X p).Chart (X.endData p (s.cuts hR hs)) R := by
  let s' := Sobolev.scale p
  refine ⟨fun t ht => ?_,fun t _ => B.U.sky_deriv t,fun t ht => h.metric p (hR.trans ht),
    fun t ht => (h.regular (hR.trans ht)).tangent,
    fun t ht => h.weak_divergence p (hR.trans ht),fun t ht => ?_,fun t ht => ?_,?_,?_⟩
  · change HasDerivAt (B.Q.scalar p) (X.kappaScalar p t * B.Q.scalar p t) t
    refine (B.Q.scalar_deriv p t).congr_deriv ?_
    apply Scalar.ext
    intro x
    rw [Scalar.mul_apply]
    change Sobolev.values (B.Q.dot.scalar p t) x =
      Sobolev.values (X.kappaScalar p t) x * Sobolev.values (B.Q.scalar p t) x
    rw [B.Q.dot.scalar_value,s.kappaScalar_eq (hR.trans ht),B.Q.scalar_value]
    exact h.lapse t (hR.trans ht) x
  · exact .of_forall (s.represents_cuts hR hs (le_of_lt ht)).z
  · refine .of_forall fun x => ?_
    change Sobolev.values (B.Q.scalar p t) x * X.pressure.atPoint t x =
      roundDiv (B.U.atRadius t) x - B.V.atPoint t x / t ^ 2
    rw [B.Q.scalar_value]
    exact h.expansion t (hR.trans ht) x
  · exact hn.lapse.congr' (.of_forall fun t => integral_congr_ae (.of_forall fun x =>
      congrArg (fun y : ℝ => ‖y - 1‖) (B.Q.scalar_value p t x).symm))
  refine hn.shift.congr' (.of_forall fun t => integral_congr_ae ?_)
  filter_upwards [B.U.sky_ae t] with x hx
  exact congrArg norm hx.symm

theorem identification (hn : B.Normalized) (s : X.Solves p a) {P : ℝ × Fit.E3}
    (hP : Tendsto X.normalized atTop (𝓝 P)) : Tendsto B.moments atTop (𝓝 P) := by
  let s' := Sobolev.scale p
  obtain ⟨R,hR,hs⟩ := s.exterior
  let F := s.cuts hR hs
  let Y := X.endData p F
  have hy : Y.Solves R := s.evolution hR hs
  rw [energy_eq s hR hs hP]
  exact ((h.chart hn s hR hs).identification hy).congr' (.of_forall fun r =>
    (B.data_moments X p r).symm)

theorem mass_aspect (hn : B.Normalized) (s : X.Solves p a) {P : ℝ × Fit.E3}
    (hP : Tendsto X.normalized atTop (𝓝 P)) {m : Sph → ℝ} (hm : Integrable m skyMeasure)
    (hl : Tendsto (fun r => ∫ x, ‖B.mass r x - m x‖ ∂skyMeasure) atTop (𝓝 0)) :
    Avg m P.1 ∧ Avg (fun x => m x • (x:Fit.E3)) P.2 := by
  let s' := Sobolev.scale p
  obtain ⟨R,hR,hs⟩ := s.exterior
  let F := s.cuts hR hs
  let Y := X.endData p F
  have hy : Y.Solves R := s.evolution hR hs
  rw [energy_eq s hR hs hP]
  exact (h.chart hn s hR hs).mass_aspect hy hm hl

end Coordinates

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
