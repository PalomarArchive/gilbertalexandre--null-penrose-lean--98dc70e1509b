module

public import NullPenrose.Uniformization.FGRestFrame

/-!
# A common sheet in fixed generator labels

For each finite sky, the physical area radius transforms by the square
root of its area Jacobian. The common affine parameter is normalized
to initial radial speed one. No convergence of the affine scale or
terminal time in this gauge is imposed. The unbounded FG radii force
the common endpoints to escape every compact interval. Saturation
then forces the radial profile to be affine on every generator.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

namespace Rest


/-- Radius on the physical branch of a finite characteristic sheet. -/
def ray (S : Physical) (x : Sph) (s : ℝ) : ℝ := Real.sqrt (S.q (s,pt x))

lemma ray_pos (S : Physical) (x : Sph) (s : ℝ) : 0 < ray S x s := Real.sqrt_pos.mpr (S.q_pos _)

lemma time_eq (S : Physical) {x : Sph} {w : ℝ × ℝ} (h : Observer.n w = pt x) :
    time S x = (S.X w).T := by rw [time,← h,S.graph]; rfl

lemma ray_eq (S : Physical) {x : Sph} {w : ℝ × ℝ} (h : Observer.n w = pt x)
    {s : ℝ} (hs : s ∈ Icc 0 (time S x)) : ray S x s = (S.X w).r s := by
  rw [time_eq S h] at hs
  rw [ray,← h]
  change Real.sqrt (S.q (s,nVec w.1 w.2)) = _
  rw [S.q_eq w hs,Real.sqrt_sq ((S.X w).r_pos hs.1).le]

lemma ray_last (S : Physical) (x : Sph) :
    ray S x (time S x) = time S x + intercept S x := by
  obtain ⟨w,h⟩ := represents x
  rw [ray_eq S h ⟨(time_pos S x).le,le_rfl⟩,time_eq S h,(S.X w).r_tail le_rfl,S.radius,
    intercept,← h]
  rfl

lemma ray_trapped (S : Physical) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    initial S x ≤ ray S x s - s ∧ ray S x s - s ≤ intercept S x := by
  obtain ⟨w,h⟩ := represents x
  rw [ray_eq S h hs]
  rw [time_eq S h] at hs
  exact trapped S x h hs

/-- Geometric identifications of the finite optical radii.
The label sends a point in the finite sky to the fixed limiting sky.
The finite affine parameter is the common parameter times scale. -/
structure Clock (S : ℕ → Physical) where
  v : Sph → ℝ → ℝ
  continuous : Continuous v.uncurry
  normalized : ∀ x, HasDerivAt (v x) 1 0
  label : ℕ → Sph → Sph
  aligned : ∀ x, Tendsto (fun n => label n x) atTop (𝓝 x)
  jac : ℕ → Sph → ℝ
  positive : ∀ n x, 0 < jac n x
  measure_limit : ∀ x, Tendsto (fun n => jac n x) atTop (𝓝 1)
  scale : ℕ → Sph → ℝ
  expanding : ∀ n x, 0 < scale n x
  area : ∀ n x, ∀ s ∈ Icc 0 (time (S n) x),
    ray (S n) x s = jac n x * v (label n x) (s / scale n x)

variable {S : ℕ → Physical} {a : ℝ} {x : Sph}

namespace Clock

variable (C : Clock S)

/-- Assign the terminal time of each generator in the common parameter. -/
def stop (n : ℕ) (x : Sph) := time (S n) x / C.scale n x

lemma stop_pos (n : ℕ) (x : Sph) : 0 < C.stop n x := div_pos (time_pos _ _) (C.expanding n x)

lemma last (n : ℕ) (x : Sph) :
    time (S n) x + intercept (S n) x =
      C.jac n x * C.v (C.label n x) (C.stop n x) :=
  (ray_last _ _).symm.trans (C.area n x _ ⟨(time_pos _ _).le,le_rfl⟩)

theorem stop_limit (h : Tendsto (fun n => time (S n) x + intercept (S n) x) atTop atTop) :
    Tendsto (fun n => C.stop n x) atTop atTop := by
  apply tendsto_atTop.2
  intro T
  obtain ⟨M,hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0:ℝ)) (b := T))).exists_bound_of_continuousOn
    C.continuous.continuousOn
  filter_upwards [h.eventually (eventually_gt_atTop (2 * |M|)),
    (C.measure_limit x).eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with n hn hκ
  by_contra! ht
  have hu := hM (C.label n x,C.stop n x) ⟨mem_univ _,(C.stop_pos _ _).le,ht.le⟩
  rw [Real.norm_eq_abs] at hu
  rw [C.last] at hn
  exact hn.not_ge ((mul_le_mul_of_nonneg_left ((abs_le.mp hu).2.trans (le_abs_self M))
    (C.positive n x).le).trans (mul_le_mul_of_nonneg_right hκ (abs_nonneg _)))

lemma at_time (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (C.stop n x)) :
    C.scale n x * s ∈ Icc 0 (time (S n) x) :=
  ⟨mul_nonneg (C.expanding _ _).le hs.1,(mul_comm _ _).trans_le
    ((le_div_iff₀ (C.expanding n x)).mp hs.2)⟩

lemma profile (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (C.stop n x)) :
    ray (S n) x (C.scale n x * s) = C.jac n x * C.v (C.label n x) s := by
  rw [C.area _ _ _ (C.at_time n x hs),mul_div_cancel_left₀ _ (C.expanding n x).ne']

variable {k : ℕ → ℕ}

lemma sampled_limit (hk : Tendsto k atTop atTop) (hs : Tendsto (fun n => C.stop n x) atTop atTop)
    {s : ℝ} (ht : 0 ≤ s) :
    Tendsto (fun i => ray (S (k i)) x (C.scale (k i) x * s)) atTop (𝓝 (C.v x s)) := by
  have h := ((C.measure_limit x).mul
    (((C.continuous.uncurry_right s).tendsto x).comp (C.aligned x))).comp hk
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [((hs.comp hk).eventually (eventually_ge_atTop s))] with n hn
  exact (C.profile _ x ⟨ht,hn⟩).symm

lemma sampled_delay (hk : Tendsto k atTop atTop) (hs : Tendsto (fun n => C.stop n x) atTop atTop)
    (hg : Good (S ∘ k) a x) {s : ℝ} (ht : 0 ≤ s) :
    Tendsto (fun i => ray (S (k i)) x (C.scale (k i) x * s) - C.scale (k i) x * s)
      atTop (𝓝 a) := by
  apply hg.trapped_limit
  filter_upwards [((hs.comp hk).eventually (eventually_ge_atTop s))] with n hn
  exact ray_trapped _ _ (C.at_time _ x ⟨ht,hn⟩)

theorem affine_of_good (hk : Tendsto k atTop atTop)
    (hs : Tendsto (fun n => C.stop n x) atTop atTop) (hg : Good (S ∘ k) a x) :
    ∀ t, 0 ≤ t → C.v x t = a + t := by
  have hscale : Tendsto (fun i => C.scale (k i) x) atTop (𝓝 (C.v x 1 - a)) := by
    simpa only [mul_one,sub_sub_cancel] using
      (C.sampled_limit hk hs zero_le_one).sub (C.sampled_delay hk hs hg zero_le_one)
  have heq (t : ℝ) (ht : 0 ≤ t) : C.v x t = a + (C.v x 1 - a) * t := by
    have h := (C.sampled_delay hk hs hg ht).add (hscale.mul_const t)
    simp only [sub_add_cancel] at h
    exact tendsto_nhds_unique (C.sampled_limit hk hs ht) h
  have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul (C.v x 1 - a)).const_add a).hasDerivWithinAt
    (s := Ici 0)).congr heq (heq _ le_rfl)
  have hv := ((C.normalized x).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hd.derivWithin (uniqueDiffWithinAt_Ici 0))
  simp only [mul_one] at hv
  intro t ht
  rw [heq t ht,← hv,one_mul]

/-- Continuity removes the exceptional set of generators. -/
theorem affine (hcap : ∀ x, Tendsto (fun n => time (S n) x + intercept (S n) x) atTop atTop)
    (hk : Tendsto k atTop atTop) (hg : ∀ᵐ x ∂skyMeasure, Good (S ∘ k) a x) :
    ∀ x t, 0 ≤ t → C.v x t = a + t := by
  let _ := round_sky_full_support
  intro y t ht
  have h : (fun x => C.v x t) =ᵐ[skyMeasure] (fun _ => a + t) := by
    filter_upwards [hg] with x hx
    exact C.affine_of_good hk (C.stop_limit (hcap x)) hx t ht
  exact congrFun (Measure.eq_of_ae_eq h (C.continuous.uncurry_right t) continuous_const) y

end Clock

namespace Exhaustion

variable {A : Data} {B : A.Atlas} {O : Observer} (D : Exhaustion B a)

theorem affine (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O)
    (he : A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mν A.nu a ^ 2))
    (C : Clock (D.boosted O)) : ∀ x t, 0 ≤ t → C.v x t = a + t := by
  obtain ⟨k,hk,hg⟩ := D.good_rays hn ha ho he
  exact C.affine (D.cap_limit O) hk.tendsto_atTop (hg.mono fun _ h => h.1)

end Exhaustion

end Rest

end NullPenrose.Uniformization.FG
end
