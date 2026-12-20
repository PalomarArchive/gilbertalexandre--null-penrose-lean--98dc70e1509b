module

public import NullPenrose.Uniformization.SobolevLuminosity

/-!
# The exterior interval in the Sobolev norm

The smooth classical equations supply the area, cone and covariant
tensor conditions. Distributional convergence and the first weighted
integral force the angular metric to lie in the uniformization
neighborhood on an entire exterior interval.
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

def sphereAt (p : Ex) : TensorAt p := @Sky.round (Sobolev.alpha p) (Sobolev.scale p)

namespace Fields

def kappaScalar (X : Fields) (p : Ex) (r : ℝ) : ScalarAt p := by
  let s := Sobolev.scale p
  exact nonaffinity r (X.g.sky p r) (X.g.dot.sky p r) (X.j.scalar p r)

def Y (X : Fields) (p : Ex) (r : ℝ) : OneForm := by
  let s := Sobolev.scale p
  exact asForm (shearDiv_cont (X.g.sky_extends p r) (X.g.dot.sky_extends p r).at_one)

lemma Y_ae (X : Fields) (p : Ex) (r : ℝ) :
    (X.Y p r : Sph → Fit.E3) =ᵐ[skyMeasure] vector (X.divShear r) := by
  let s := Sobolev.scale p
  exact asForm_ae (shearDiv_cont (X.g.sky_extends p r) (X.g.dot.sky_extends p r).at_one)

namespace Solves

variable {X : Fields} {p : Ex} {a r : ℝ} (h : X.Solves p a)

include h

theorem covariant (hr : a < r) :
    @Covariant (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r) := by
  let s := Sobolev.scale p
  exact covariant_of_entries (X.g.sky_extends p r) (h.symm r hr) (h.normal r hr)

theorem unit_area (hr : a < r) :
    @UnitArea (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r) := by
  let s := Sobolev.scale p
  exact unit_area_of_entries (X.g.sky_extends p r) (h.covariant hr) (h.determinant r hr)

theorem deriv_covariant (hr : a < r) :
    @Covariant (Sobolev.alpha p) (Sobolev.scale p) (X.g.dot.sky p r) := by
  let s := Sobolev.scale p
  exact covariant_deriv (X.g.sky_deriv p r)
    (mem_of_superset (Ioi_mem_nhds hr) fun _ ht => h.covariant ht)

theorem w_tangent (hr : a < r) : TangentForm (X.w.atRadius r) :=
  ⟨X.w.regular r, h.tangent r hr⟩

theorem J_tangent (hr : a < r) : TangentForm (X.J.atRadius r) :=
  ⟨X.J.regular r, h.mixed r hr⟩

theorem matter (hr : a < r) :
    @MatterCone (Sobolev.alpha p) (Sobolev.scale p) r (X.g.sky p r)
      (X.j.scalar p r) (X.e.atPoint r) (X.J.sky r) := by
  let s := Sobolev.scale p
  refine ⟨(h.J_tangent hr).tangent, .of_forall (fun x => ?_),
    .of_forall (h.incoming r hr), ?_⟩
  · change 0 ≤ Sobolev.values (X.j.scalar p r) x
    rw [X.j.scalar_value]
    exact h.outgoing r hr x
  filter_upwards [X.J.sky_ae r] with x hx
  rw [hx, ← X.square_eq p (h.J_tangent hr)]
  change X.square X.J r x ≤ 4 * r ^ 2 * (Sobolev.values (X.j.scalar p r) x * X.e.atPoint r x)
  rw [X.j.scalar_value]
  exact h.cone r hr x

theorem kappaScalar_eq (hr : a < r) (x : Sph) :
    Sobolev.values (X.kappaScalar p r) x = X.kappa r (pt x) := by
  let s := Sobolev.scale p
  change nonaffinity r (X.g.sky p r) (X.g.dot.sky p r) (X.j.scalar p r) x = _
  rw [kappa, traceSq_eq (X.g.sky_extends p r) (X.g.dot.sky_extends p r).at_one
    (h.deriv_covariant hr), nonaffinity, Scalar.smul_apply, Scalar.add_apply, Scalar.smul_apply]
  exact congrArg (fun t => r / 2 * (shearSq (X.g.sky p r) (X.g.dot.sky p r) x + 2 * t))
    (X.j.scalar_value p r x)

theorem grad_kappa (hr : a < r) :
    ∀ᵐ x ∂skyMeasure, ∀ i, Sobolev.weakGrad p (X.kappaScalar p r) x i =
      Sobolev.tangentD i (X.kappa r) (pt x) := by
  let s := Sobolev.scale p
  exact ae_all_iff.mpr fun i => (classical_sobolev p).trace (X.kappaScalar p r) i (X.kappa r)
    (X.kappa_cont p r) (h.kappaScalar_eq hr)

theorem metric_bound :
    IntegrableOn (fun t => t ^ 2 * ‖X.g.dot.sky p t‖ ^ 2) (Ioi a) := by
  let C := 1 + 2 * Sobolev.morreyCost p
  have hmeas : Continuous (fun t => t ^ 2 * ‖X.g.dot.sky p t‖ ^ 2) :=
    (continuous_id.pow 2).mul ((X.g.dot.sky_cont p).norm.pow 2)
  refine (h.metric_energy.integrable.const_mul (C ^ 2)).mono' hmeas.aestronglyMeasurable
    (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (X.g.dot.sky_norm p t) 2) (sq_nonneg t)).trans_eq ?_
  unfold C
  ring

theorem flux_bound :
    IntegrableOn (fun t => t ^ 2 * ‖X.j.scalar p t‖) (Ioi a) := by
  let C := 1 + 2 * Sobolev.morreyCost p
  have hmeas : Continuous (fun t => t ^ 2 * ‖X.j.scalar p t‖) :=
    (continuous_id.pow 2).mul (X.j.scalar_cont p).norm
  refine (h.flux_energy.integrable.const_mul C).mono' hmeas.aestronglyMeasurable
    (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (X.j.scalar_norm p t) (sq_nonneg t)).trans_eq ?_
  unfold C
  ring

theorem distributional :
    @DistributionalRound (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p) := by
  let s := Sobolev.scale p
  rintro ⟨i,j⟩ φ hφ
  simp only [Pi.sub_apply, Scalar.sub_apply, ← (X.g.sky_extends p _).eq, round_entry]
  exact h.distribution i j φ hφ

theorem round_limit : Tendsto (X.g.sky p) atTop (𝓝 (sphereAt p)) := by
  let s := Sobolev.scale p
  exact (h.distributional.estimates h.positive (fun t _ => X.g.sky_deriv p t) h.metric_bound).2.1

theorem exterior : ∃ R, a < R ∧ ∀ t ≥ R, ‖X.g.sky p t - sphereAt p‖ ≤ 1/24 := by
  have hn := (tendsto_iff_norm_sub_tendsto_zero.mp h.round_limit).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/24))
  obtain ⟨R,hR⟩ := eventually_atTop.1 hn
  exact ⟨max R (a+1), lt_of_lt_of_le (by linarith) (le_max_right _ _),
    fun t ht => hR t ((le_max_left _ _).trans ht)⟩

end Solves

end Fields

end

end NullPenrose.Uniformization.Bondi.Luminosity
