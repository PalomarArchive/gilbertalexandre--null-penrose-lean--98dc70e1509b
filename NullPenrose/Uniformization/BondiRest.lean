module

public import NullPenrose.Uniformization.BondiPenrose
public import NullPenrose.Uniformization.SkyRadialJacobian

/-!
# Lorentz action on a cut of null infinity

The same physical cut has two sets of angular labels. A boost rescales
the area measure by the inverse square of the time factor. Its action
on a mass aspect of weight three therefore induces the ordinary
Lorentz action on the four integrated translation charges.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

variable (O : Observer)

/-- Change from the original directions to the observer's directions. -/
def sky : Sph ≃ₜ Sph where
  toFun x := ⟨WithLp.toLp 2 (O.y (pt x)),
    mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one (O.yp (pt_dot_self x)))⟩
  invFun x := ⟨WithLp.toLp 2 (O.x (pt x)),
    mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one (O.xp (pt_dot_self x)))⟩
  left_inv x := sph_ext (O.xy (pt_dot_self x))
  right_inv x := sph_ext (O.yx (pt_dot_self x))
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp
    ((Boost.act_C2 O.v O.t).continuous.comp continuous_pt)).subtype_mk _
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp
    ((Boost.act_C2 O.v (-O.t)).continuous.comp continuous_pt)).subtype_mk _

lemma sky_apply (x : Sph) : pt (sky O x) = O.y (pt x) := rfl

def factor (x : Sph) := O.f (pt x)

lemma factor_positive (x : Sph) : 0 < factor O x := O.fpos _

lemma factor_cont : Continuous (factor O) :=
  (Boost.fac_C2 _ _).continuous.comp continuous_pt

theorem sky_measure : MeasurePreserving (sky O)
    (skyMeasure.withDensity fun x => ENNReal.ofReal ((factor O x ^ 2)⁻¹)) skyMeasure := by
  refine AngularMeasure.change_of_sky (sky_apply O)
    (fun x => (Boost.act_C2 O.v O.t).differentiable (by norm_num) _)
    ((factor_cont O).measurable.pow_const (2:ℕ)).inv (fun _ => inv_nonneg.mpr (sq_nonneg _)) ?_
  intro x
  obtain ⟨u,v,H⟩ := CK.frame_at (pt_dot_self x)
  refine ⟨u,v,H,?_⟩
  have he {u v : V3} (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0) :
      factor O x ^ 2 * (fderiv ℝ O.y (pt x) u ⬝ᵥ fderiv ℝ O.y (pt x) v) = u ⬝ᵥ v :=
    Boost.conformal O.unit O.t (pt_dot_self x) hu hv
  have hu := he H.hux H.hux
  have hv := he H.hvx H.hvx
  have huv := he H.hux H.hvx
  rw [H.hu] at hu
  rw [H.hv] at hv
  rw [H.huv] at huv
  have h := factor_positive O x
  dsimp only
  field_simp
  linear_combination (factor O x ^ 2 * (fderiv ℝ O.y (pt x) v ⬝ᵥ fderiv ℝ O.y (pt x) v)) * hu +
    hv - (factor O x ^ 2 * (fderiv ℝ O.y (pt x) u ⬝ᵥ fderiv ℝ O.y (pt x) v)) * huv

abbrev Four := ℝ × Fit.E3

def axis : Fit.E3 := WithLp.toLp 2 O.v
lemma axis_norm : ‖axis O‖ = 1 := norm_toLp_eq_one O.unit

def action : Four →L[ℝ] Four :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (cosh O.t * p.1 + sinh O.t * inner ℝ (axis O) p.2,
        p.2 + ((cosh O.t - 1) * inner ℝ (axis O) p.2 + sinh O.t * p.1) • axis O)
      map_add' := by
        intro p q
        ext1
        · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
          ring
        · simp only [Prod.snd_add, Prod.fst_add, inner_add_right, mul_add, add_smul]
          abel
      map_smul' := by
        intro c p
        ext1
        · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
            smul_eq_mul, real_inner_smul_right]
          ring
        · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
            smul_eq_mul, real_inner_smul_right, smul_add, smul_smul]
          congr 2
          ring }

def direction (x : Sph) : Four := (1, x)

theorem action_direction (x : Sph) :
    action O (direction x) = factor O x • direction (sky O x) := by
  have he : inner ℝ (axis O) (x:Fit.E3) = O.v ⬝ᵥ pt x := inner_eq_coordinates _ _
  ext1
  · change cosh O.t * 1 + sinh O.t * inner ℝ (axis O) (x:Fit.E3) = O.f (pt x) * 1
    rw [he, Observer.f, Boost.fac_eq O.unit O.t (pt_dot_self x), Boost.raw, mul_one, mul_one]
  · change (x:Fit.E3) + ((cosh O.t - 1) * inner ℝ (axis O) (x:Fit.E3) + sinh O.t * 1) •
      axis O = O.f (pt x) • (sky O x:Fit.E3)
    rw [he, mul_one]
    exact congrArg (WithLp.toLp 2) (Boost.fac_act O.v O.t (pt x)).symm

def current (m : Sph → ℝ) (x : Sph) : Four := m x • direction x

def momentum (m : Sph → ℝ) := ∫ x, current m x ∂skyMeasure

lemma current_integrable {m : Sph → ℝ} (hm : Integrable m skyMeasure) :
    Integrable (current m) skyMeasure := by
  have hc : Continuous direction := continuous_const.prodMk continuous_subtype_val
  refine hm.norm.mono' (hm.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [current, norm_smul]
  simp [direction, Prod.norm_def, mem_sphere_zero_iff_norm.mp x.property]

lemma components {m : Sph → ℝ} (hm : Integrable m skyMeasure) :
    momentum m = (∫ x, m x ∂skyMeasure, ∫ x : Sph, m x • (x:Fit.E3) ∂skyMeasure) := by
  ext1
  · have h := (ContinuousLinearMap.fst ℝ ℝ Fit.E3).integral_comp_comm (current_integrable hm)
    simpa [current, direction, momentum] using h.symm
  · exact ((ContinuousLinearMap.snd ℝ ℝ Fit.E3).integral_comp_comm (current_integrable hm)).symm

variable {m m' : Sph → ℝ}

lemma pulled_current (h : ∀ x, m' (sky O x) = factor O x ^ 3 * m x) (x : Sph) :
    (factor O x ^ 2)⁻¹ • current m' (sky O x) = action O (current m x) := by
  rw [current, current, h, map_smul, action_direction, smul_smul, smul_smul]
  have hp := factor_positive O x
  congr 1
  field_simp

theorem covariance (hm : Integrable m skyMeasure)
    (h : ∀ x, m' (sky O x) = factor O x ^ 3 * m x) :
    Integrable m' skyMeasure ∧ momentum m' = action O (momentum m) := by
  have he : Measurable (fun x => ENNReal.ofReal ((factor O x ^ 2)⁻¹)) :=
    ((factor_cont O).measurable.pow_const (2:ℕ)).inv.ennreal_ofReal
  have hμ := sky_measure O
  have h' : Integrable (current m') skyMeasure := by
    rw [← hμ.integrable_comp_emb (sky O).measurableEmbedding,
      integrable_withDensity_iff_integrable_smul' he
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)),
      pulled_current O h]
    exact (action O).integrable_comp (current_integrable hm)
  constructor
  · simpa [current, direction] using h'.fst
  · rw [momentum, ← hμ.integral_comp (sky O).measurableEmbedding,
      integral_withDensity_eq_integral_toReal_smul he
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)), pulled_current O h]
    exact (action O).integral_comp_comm (current_integrable hm)

def invariant (P : Four) : ℝ := P.1^2 - ‖P.2‖^2

lemma action_time (P : Four) :
    (action O P).1 = cosh O.t * P.1 + sinh O.t * inner ℝ (axis O) P.2 := rfl

lemma action_space (P : Four) :
    (action O P).2 =
      P.2 + ((cosh O.t - 1) * inner ℝ (axis O) P.2 + sinh O.t * P.1) • axis O := rfl

theorem lorentz (P : Four) : invariant (action O P) = invariant P := by
  rw [invariant, invariant, action_time, action_space, norm_add_sq_real, real_inner_smul_right,
    real_inner_comm (axis O), norm_smul, Real.norm_eq_abs, axis_norm, mul_one, sq_abs]
  linear_combination (P.1 ^ 2 - inner ℝ (axis O) P.2 ^ 2) * cosh_sq_sub_sinh_sq O.t

theorem rest_exists (P : Four) (ht : ‖P.2‖ < P.1) :
    ∃ O : Observer, action O P = (Real.sqrt (invariant P), 0) := by
  have hp := (norm_nonneg P.2).trans_lt ht
  have hi : 0 < invariant P := sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg P.2]) ht)
  let M := Real.sqrt (invariant P)
  have hm : 0 < M := Real.sqrt_pos.mpr hi
  have hsq : M^2 = P.1^2 - ‖P.2‖^2 := Real.sq_sqrt hi.le
  obtain ⟨v,hv,hd⟩ := SkyMomentum.opposite_axis P.2
  let t := arsinh (‖P.2‖ / M)
  have hs : sinh t = ‖P.2‖ / M := sinh_arsinh _
  have hc : cosh t * M = P.1 := by
    have he := cosh_sq_sub_sinh_sq t
    rw [hs] at he
    field_simp at he
    apply (sq_eq_sq₀ (mul_pos (cosh_pos t) hm).le hp.le).mp
    rw [mul_pow]
    nlinarith
  let O : Observer := ⟨v,t,hv⟩
  have hE : (action O P).1 = M := by
    rw [action_time]
    change cosh t * P.1 + sinh t * inner ℝ (WithLp.toLp 2 v : Fit.E3) P.2 = M
    rw [hd, hs]
    field_simp
    linear_combination P.1 * hc - hsq
  refine ⟨O, Prod.ext hE ?_⟩
  have hi' := lorentz O P
  rw [invariant, hE, hsq, invariant] at hi'
  exact norm_eq_zero.mp (by nlinarith)

theorem rest_iff (P : Four) (ht : ‖P.2‖ < P.1) {a : ℝ} (ha : 0 < a) :
    P.1 = Real.sqrt (‖P.2‖^2 + (a/2)^2) ↔ ∃ O : Observer, action O P = (a/2, 0) := by
  constructor
  · intro he
    obtain ⟨O,hO⟩ := rest_exists P ht
    have hI : invariant P = (a/2)^2 := by
      rw [invariant, he, Real.sq_sqrt (by positivity), add_sub_cancel_left]
    rw [hI, Real.sqrt_sq (by positivity)] at hO
    exact ⟨O,hO⟩
  · rintro ⟨O,hO⟩
    have hI := lorentz O P
    rw [hO] at hI
    simp [invariant] at hI
    rw [show ‖P.2‖^2 + (a/2)^2 = P.1^2 by linarith,
      Real.sqrt_sq ((norm_nonneg P.2).trans ht.le)]

/-- The boosted mass aspect as a function on the new sky. -/
def transformed (m : Sph → ℝ) (x : Sph) :=
  factor O ((sky O).symm x)^3 * m ((sky O).symm x)

theorem transformed_apply (m : Sph → ℝ) (x : Sph) :
    transformed O m (sky O x) = factor O x ^ 3 * m x := by
  simp [transformed]

theorem rest_mass (hm : Integrable m skyMeasure)
    (ht : ‖(momentum m).2‖ < (momentum m).1) :
    ∃ O : Observer, Integrable (transformed O m) skyMeasure ∧
      momentum (transformed O m) = (Real.sqrt (invariant (momentum m)), 0) := by
  obtain ⟨O,hO⟩ := rest_exists (momentum m) ht
  have h := covariance O hm (transformed_apply O m)
  exact ⟨O, h.1, h.2.trans hO⟩

theorem equality_iff_rest (hm : Integrable m skyMeasure)
    (ht : ‖(momentum m).2‖ < (momentum m).1) {a : ℝ} (ha : 0 < a) :
    (momentum m).1 = Real.sqrt (‖(momentum m).2‖^2 + (a/2)^2) ↔
      ∃ O : Observer, Integrable (transformed O m) skyMeasure ∧
        momentum (transformed O m) = (a/2, 0) := by
  rw [rest_iff _ ht ha]
  constructor
  · rintro ⟨O,hO⟩
    have h := covariance O hm (transformed_apply O m)
    exact ⟨O, h.1, h.2.trans hO⟩
  · rintro ⟨O,_,hO⟩
    exact ⟨O, (covariance O hm (transformed_apply O m)).2.symm.trans hO⟩

end Rest

end NullPenrose.Uniformization.Bondi
