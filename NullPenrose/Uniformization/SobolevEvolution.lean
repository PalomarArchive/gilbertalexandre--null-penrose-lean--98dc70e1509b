module

public import NullPenrose.Uniformization.SobolevExterior

/-!
# From pointwise constraints to Banach-valued evolution

The pointwise connection equation lifts to an equation of square
integrable one-forms. The expansion equation gives an equation in
the dual via the bounded inclusion of continuous functions. All
angular terms in both equations use the same pointwise input.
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


namespace Fields

/-- The values of the four angular densities on one cut. -/
structure Represents (X : Fields) (r : ℝ) (F : AngularData) : Prop where
  z : ∀ x, F.z x = X.z.atPoint r x
  k : ∀ x, F.k x = X.curvature r x - 1
  div : ∀ x, F.div x = X.div r x
  square : ∀ x, F.sq x = X.square X.w r x

lemma Represents.aspect {X : Fields} {r : ℝ} {F : AngularData} (h : X.Represents r F)
    (τ : ℝ) : F.aspect r τ = X.aspect τ r := by
  funext x
  simp only [AngularData.aspect, Fields.aspect, h.z, h.k, h.div, h.square]

def gradient (X : Fields) (p : Ex) (r : ℝ) := Sobolev.weakGrad p (X.kappaScalar p r)

def endData (X : Fields) (p : Ex) (F : ℝ → AngularData) : EndAt p := by
  let s := Sobolev.scale p
  exact ⟨Sobolev.bondiGradient p, X.g.sky p, X.g.dot.sky p, X.w.sky, X.Y p, F,
    X.j.scalar p, X.e.atPoint, X.e.integrable, X.J.sky⟩

namespace Solves

variable {X : Fields} {p : Ex} {a r R : ℝ} (h : X.Solves p a)

include h

theorem connection_eq (hr : a < r) :
    r ^ 2 • X.w.dot.sky r + (2*r) • X.w.sky r =
      r ^ 2 • connectionRhs (X.Y p) (X.gradient p) X.J.sky r := by
  unfold connectionRhs
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (r ^ 2 • X.w.dot.sky r) ((2*r) • X.w.sky r),
    Lp.coeFn_smul (r ^ 2) (X.w.dot.sky r), Lp.coeFn_smul (2*r) (X.w.sky r),
    Lp.coeFn_smul (r ^ 2) (-X.Y p r + (X.gradient p r + X.J.sky r)),
    Lp.coeFn_add (-X.Y p r) (X.gradient p r + X.J.sky r), Lp.coeFn_neg (X.Y p r),
    Lp.coeFn_add (X.gradient p r) (X.J.sky r), X.w.dot.sky_ae r,
    X.w.sky_ae r, X.Y_ae p r, h.grad_kappa hr, X.J.sky_ae r] with
    x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₂, Pi.add_apply,
    Pi.smul_apply, Pi.neg_apply]
  ext i
  change r ^ 2 * (X.w.dot i).atPoint r x + 2 * r * (X.w i).atPoint r x =
    r ^ 2 * (-X.divShear r i (pt x) + (Sobolev.weakGrad p (X.kappaScalar p r) x i +
      (X.J i).atPoint r x))
  rw [h₁₁, add_comm, ← add_assoc]
  exact h.connection r hr x i

theorem connection_deriv (hr : a < r) :
    HasDerivAt (fun t => t ^ 2 • X.w.sky t)
      (r ^ 2 • connectionRhs (X.Y p) (X.gradient p) X.J.sky r) r := by
  rw [← h.connection_eq hr]
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply] using!
    ((hasDerivAt_id' r).pow 2).smul (X.w.sky_deriv r)

theorem luminosity_eq {F : AngularData} (hr : a < r) (hF : X.Represents r F) (x : Sph) :
    @AngularData.rhs (Sobolev.alpha p) (Sobolev.scale p) F r (X.kappaScalar p r)
      (X.e.atPoint r) x = X.z.dot.atPoint r x := by
  let s := Sobolev.scale p
  have hk : X.kappaScalar p r x = X.kappa r (pt x) := h.kappaScalar_eq hr x
  simp only [AngularData.rhs, hF.z, hF.k, hF.div, hF.square, hk]
  linarith only [h.luminosity r hr x]

theorem luminosity_deriv {F : ℝ → AngularData} (hR : a < R)
    (hF : ∀ t > R, X.Represents t (F t)) (hr : R < r) :
    let _s := Sobolev.scale p
    HasDerivAt (X.endData p F).aspect.z ((X.endData p F).aspect.dz r) r := by
  let s := Sobolev.scale p
  have hd : (X.endData p F).aspect.dz r = density (X.z.dot.integrable r) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [Aspect.dz, density_apply, density_apply]
    apply integral_congr_ae
    exact .of_forall fun x => congrArg (u x * ·) (h.luminosity_eq (hR.trans hr) (hF r hr) x)
  dsimp only
  rw [hd]
  refine (intoDual_deriv X.z r).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with t ht
  apply ContinuousLinearMap.ext
  intro u
  rw [Aspect.z, density_apply, density_apply]
  apply integral_congr_ae
  exact .of_forall fun x => congrArg (u x * ·) ((hF t ht).z x)

/-- An auxiliary family on the entire real line, obtained by keeping
the first exterior cut fixed below the chosen radius. -/
def cuts (hR : a < R) (hs : ∀ t ≥ R, ‖X.g.sky p t - sphereAt p‖ ≤ 1/24)
    (t : ℝ) : AngularData := by
  let s := Sobolev.scale p
  have ht := hR.trans_le (le_max_right t R)
  exact angularData (classical_sobolev p) (X.g.sky_extends p (max t R))
    (h.covariant ht) (h.unit_area ht) (hs _ (le_max_right _ _)) (h.w_tangent ht)
    (X.z.integrable (max t R))

theorem represents_cuts (hR : a < R) (hs : ∀ t ≥ R, ‖X.g.sky p t - sphereAt p‖ ≤ 1/24)
    (hr : R ≤ r) : X.Represents r (h.cuts hR hs r) := by
  let s := Sobolev.scale p
  unfold cuts angularData
  simp only [max_eq_left hr]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun x => (X.square_eq p (h.w_tangent (hR.trans_le hr)) x).symm⟩

theorem section_cuts (hR : a < R) (hs : ∀ t ≥ R, ‖X.g.sky p t - sphereAt p‖ ≤ 1/24)
    (hr : R ≤ r) :
    @Section (Sobolev.alpha p) (Sobolev.scale p) (Sobolev.bondiGradient p)
      (X.g.sky p r) (X.g.dot.sky p r) (X.w.sky r) (X.Y p r) (h.cuts hR hs r) := by
  let s := Sobolev.scale p
  have ht := hR.trans_le hr
  unfold cuts
  simp only [max_eq_left hr]
  exact classical_section (classical_sobolev p) (X.g.sky_extends p r)
    (h.covariant ht) (h.unit_area ht) (hs r hr) (X.g.dot.sky_extends p r).at_one
    (h.deriv_covariant ht) (h.w_tangent ht) (X.z.integrable r)

/-- The Banach evolution is a consequence of the ordinary luminosity equations. -/
theorem evolution (hR : a < R) (hs : ∀ t ≥ R, ‖X.g.sky p t - sphereAt p‖ ≤ 1/24) :
    @Evolution.Solves (Sobolev.alpha p) (Sobolev.scale p)
      (X.endData p (h.cuts hR hs)) R := by
  let s := Sobolev.scale p
  have hi : Ioi R ⊆ Ioi a := Ioi_subset_Ioi hR.le
  refine ⟨h.positive.trans hR, h.distributional, fun t _ => X.g.sky_deriv p t,
    fun _ ht => h.section_cuts hR hs (le_of_lt ht), fun _ ht => h.matter (hi ht),
    (X.j.scalar_cont p).aestronglyMeasurable, X.J.sky_cont.aestronglyMeasurable,
    h.metric_bound.mono_set hi, h.flux_bound.mono_set hi, h.incoming_energy.mono_set hi,
    fun _ ht => h.connection_deriv (hi ht), fun _ ht => ?_⟩
  exact h.luminosity_deriv hR (fun _ ht => h.represents_cuts hR hs (le_of_lt ht)) ht

end Solves

end Fields

end

end NullPenrose.Uniformization.Bondi.Luminosity
