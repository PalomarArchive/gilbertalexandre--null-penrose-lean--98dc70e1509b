module

public import NullPenrose.Uniformization.SkyHaar

/-!
# Three-dimensional Jacobians on oriented frames

The determinant of a linear operator can be read on any oriented
orthonormal frame. Its square on a pair tangent to the sphere is the
two-dimensional Gram determinant.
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

namespace AngularMeasure

open scoped Matrix

def columns (u v w : V3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![u,v,w] j i

lemma columns_det (u v w : V3) : (columns u v w).det = triple u v w := by
  simp [Matrix.det_fin_three, columns, triple_apply]
  ring

lemma determinant_frame (L : V3 →L[ℝ] V3) {u v w : V3} (F : Frame u v w) :
    L.det = triple (L u) (L v) (L w) := by
  have he : (LinearMap.toMatrix' L.toLinearMap) * columns u v w = columns (L u) (L v) (L w) := by
    ext i j
    have h (t : V3) := congrFun (LinearMap.toMatrix'_mulVec L.toLinearMap t) i
    fin_cases j
    · exact h u
    · exact h v
    · exact h w
  rw [← columns_det, ← he, Matrix.det_mul, LinearMap.det_toMatrix', columns_det,
    F.triple_uvx, mul_one]

lemma triple_square {u v w : V3} (hw : w ⬝ᵥ w = 1)
    (hu : w ⬝ᵥ u = 0) (hv : w ⬝ᵥ v = 0) :
    triple u v w ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  let M := columns u v w
  have he (i j : Fin 3) : (Mᵀ * M) i j = ![u,v,w] i ⬝ᵥ ![u,v,w] j := rfl
  have hm : triple u v w ^ 2 = (Mᵀ * M).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    simp only [M, columns_det, sq]
  rw [hm, Matrix.det_fin_three]
  simp [he, hw, hu, hv, dotProduct_comm u w, dotProduct_comm v w, dotProduct_comm v u, sq]

lemma rotation_abs_det (T : SkyRot) : |T.R.det| = 1 := by
  let u := eθ 0 0
  let v := eφ 0 0
  let w := nVec 0 0
  have F : Frame u v w := frameS 0 0
  have h₀ := triple_square (u := T.R u) (v := T.R v) (w := T.R w)
    (by rw [T.hdot, F.hxx]) (by rw [T.hdot, dotProduct_comm, F.hux])
    (by rw [T.hdot, dotProduct_comm, F.hvx])
  rw [T.hdot, T.hdot, T.hdot, F.hu, F.hv, F.huv] at h₀
  rw [determinant_frame T.R F]
  have hs : triple (T.R u) (T.R v) (T.R w) ^ 2 = 1 := by simpa using h₀
  rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]

def region : Set V3 := {p | 0 < p ⬝ᵥ p ∧ p ⬝ᵥ p < 1}

lemma region_open : IsOpen region :=
  (isOpen_lt continuous_const (contDiff_dot_self (k := 1)).continuous).inter
    (isOpen_lt (contDiff_dot_self (k := 1)).continuous continuous_const)

lemma region_pos : 0 < volume region := by
  refine region_open.measure_pos volume ⟨![(1/2:ℝ),0,0],?_⟩
  norm_num [region, dot3]

lemma region_finite : volume region ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
    (show volume (Metric.ball (0:V3) (1:ℝ)) < ⊤ from measure_ball_lt_top))
  intro p hp
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt (norm_ofLp_le (WithLp.toLp 2 p)) ?_
  have h₀ := hp.2
  rw [← Theorem12Fit.norm_sq_toLp] at h₀
  nlinarith

lemma radial_measurable : Measurable radialSph := by
  classical
  suffices h : Measurable (Subtype.val ∘ radialSph : V3 → Fit.E3) from
    h.subtype_mk (h := fun x => (radialSph x).property)
  have e : (Subtype.val ∘ radialSph : V3 → Fit.E3) = fun x =>
      if x ⬝ᵥ x = 0 then (north:Fit.E3) else WithLp.toLp 2 (nrm x) := by
    funext p
    simp only [Function.comp_apply, radialSph]
    split <;> rfl
  rw [e]
  refine Measurable.ite (measurableSet_eq_fun
    (contDiff_dot_self (k := 1)).continuous.measurable measurable_const) measurable_const ?_
  refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
  exact (contDiff_dot_self (k := 1)).continuous.measurable.sqrt.inv.smul measurable_id

def cone := Measure.map radialSph (volume.restrict region)

lemma cone_univ : cone univ = volume region := by
  simp [cone, Measure.map_apply radial_measurable]

instance : IsFiniteMeasure cone := ⟨by rw [cone_univ]; exact lt_top_iff_ne_top.mpr region_finite⟩

theorem cone_change {F : Sph → Sph} {J : Sph → ℝ≥0∞} {f : V3 → V3}
    {L : V3 → V3 →L[ℝ] V3} (hF : Measurable F) (hJ : Measurable J)
    (him : f '' region = region) (hinj : InjOn f region)
    (hd : ∀ p ∈ region, HasFDerivAt f (L p) p)
    (hf : ∀ p ∈ region, radialSph (f p) = F (radialSph p))
    (hdJ : ∀ p ∈ region, ENNReal.ofReal |(L p).det| = J (radialSph p)) :
    MeasurePreserving F (cone.withDensity J) cone := by
  refine ⟨hF, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume region_open.measurableSet
    (fun p hp => (hd p hp).hasFDerivWithinAt) hinj (g ∘ radialSph)
  rw [him] at h
  rw [lintegral_map hg hF]
  change (∫⁻ a, (g ∘ F) a ∂cone.withDensity J) = _
  rw [lintegral_withDensity_eq_lintegral_mul cone hJ (hg.comp hF)]
  unfold cone
  rw [lintegral_map (hJ.mul (hg.comp hF)) radial_measurable, lintegral_map hg radial_measurable]
  refine (lintegral_congr_ae ?_).trans h.symm
  filter_upwards [ae_restrict_mem region_open.measurableSet] with p hp
  simp only [Pi.mul_apply, Function.comp_apply, hdJ p hp, hf p hp]

lemma cone_invariant : invariant cone := by
  intro T
  have im : T.R '' region = region := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa [region, T.hdot] using hq
    · intro hp
      refine ⟨T.Rinv p,?_, T.hinv _⟩
      have he := T.hdot (T.Rinv p) (T.Rinv p)
      rw [T.hinv] at he
      simpa [region, ← he] using hp
  have inj : InjOn T.R region := by
    intro p _ q _ h
    apply sub_eq_zero.mp
    rw [← dotProduct_self_eq_zero, ← T.hdot, map_sub, h, sub_self, zero_dotProduct]
  have h := cone_change (L := fun _ => T.R) T.hmp.measurable
    (measurable_const (a := (1:ℝ≥0∞))) im inj (fun _ _ => T.R.hasFDerivAt)
    (fun p hp => sph_ext (by
      rw [pt_radialSph (by rw [T.hdot]; exact hp.1.ne'), nrm_map T.hdot]
      change _ = T.R (pt (radialSph p))
      rw [pt_radialSph hp.1.ne']))
    (fun _ _ => by simp [rotation_abs_det])
  simpa using h

lemma cone_eq : cone = volume region • skyMeasure := by
  simpa only [cone_univ] using unique cone_invariant

theorem sky_change {F : Sph → Sph} {J : Sph → ℝ≥0∞} {f : V3 → V3}
    {L : V3 → V3 →L[ℝ] V3} (hF : Measurable F) (hJ : Measurable J)
    (him : f '' region = region) (hinj : InjOn f region)
    (hd : ∀ p ∈ region, HasFDerivAt f (L p) p)
    (hf : ∀ p ∈ region, radialSph (f p) = F (radialSph p))
    (hdJ : ∀ p ∈ region, ENNReal.ofReal |(L p).det| = J (radialSph p)) :
    MeasurePreserving F (skyMeasure.withDensity J) skyMeasure := by
  have h := (cone_change hF hJ him hinj hd hf hdJ).map_eq
  rw [cone_eq, withDensity_smul_measure, Measure.map_smul _ hF.aemeasurable] at h
  refine ⟨hF, Measure.ext fun s _ => (ENNReal.mul_right_inj region_pos.ne' region_finite).mp ?_⟩
  exact congrArg (fun μ : Measure Sph => μ s) h

end AngularMeasure

end NullPenrose.Uniformization.Bondi
