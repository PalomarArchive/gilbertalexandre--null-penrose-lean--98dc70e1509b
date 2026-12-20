module

public import NullPenrose.Uniformization.FGObserverMetric

/-!
# Physical restrictions of a common affine sheet

The finite strips are compared in their original skies with the same
sheet in any fixed affine parameter. The affine radial speed at the
initial cut is positive by optical comparison. Its differentiable
extension comes from the coframe on a single finite strip.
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


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


open AngularFlow

/-- Fields in a fixed affine parameter and a fixed limiting sky. The
initial speed and its sign are not part of the data. -/
structure Sheet where
  q : Sph → ℝ → Endo
  regular : Continuous q.uncurry
  initial : ∀ x, DifferentiableAt ℝ (fun t => Geometry.radius x (q x t)) 0
  w : Sph → V3
  p : Sph → ℝ
  e : Sph → ℝ → ℝ
  w_cont : Continuous w
  p_cont : Continuous p
  e_cont : Continuous e.uncurry
  tangent : ∀ x, w x ⬝ᵥ pt x = 0

namespace Sheet

def radius (P : Sheet) (x : Sph) (t : ℝ) : ℝ := Geometry.radius x (P.q x t)

lemma radius_cont (P : Sheet) : Continuous P.radius.uncurry := by
  have hp : Continuous (fun p : Sph × ℝ => (p.1,P.q p.1 p.2)) :=
    continuous_fst.prodMk P.regular
  rw [Function.uncurry_def]
  simpa only [Function.comp_def,radius] using Geometry.radius_cont.comp hp

def speed (P : Sheet) (x : Sph) : ℝ := deriv (P.radius x) 0

/-- Same intrinsic metric and matter on the part of a common sheet
covered by one finite strip. The affine parameters differ by a positive
factor on each generator. -/
structure Restriction (P : Sheet) (S : Physical) (F : Diffeo) where
  scale : V3 → ℝ
  smooth : ContDiff ℝ 1 scale
  positive : ∀ x : Sph, 0 < scale (pt x)
  metric : ∀ w, ∀ s ∈ Icc 0 (S.X w).T,
    let x := skyPt w
    let M := E (S.X w) s
    Mᵀ * M = block (Geometry.pulledAxes F w) (P.q (F.φ x) (s / scale (pt x)))
  pressure : ∀ x, S.p (pt x) = scale (pt x) * P.p (F.φ x)
  torsion : ∀ x b, b ⬝ᵥ pt x = 0 → connection S x 0 ⬝ᵥ b =
    P.w (F.φ x) ⬝ᵥ fderiv ℝ F.F (pt x) b + backShift scale (pt x) ⬝ᵥ b
  matter : ∀ x, ∀ s ∈ Icc 0 (time S x), S.shiftE (backShift scale) (s,pt x) =
    P.e (F.φ x) (s / scale (pt x))

namespace Restriction
variable {P : Sheet} {S : Physical} {F : Diffeo} (R : P.Restriction S F)

def boost (O : Observer) : P.Restriction (O.physical S) (F.comp (celestial O).symm) where
  scale := O.scale R.scale
  smooth := Reboost.scale_smooth O R.smooth
  positive := Reboost.scale_positive O R.positive
  metric w := Reboost.metric O w S F R.scale P.q R.metric
  pressure := Reboost.pressure O S F R.scale P.p R.pressure
  torsion := Reboost.torsion O S R.smooth R.positive F P.w R.torsion
  matter := Reboost.matter O S R.smooth R.positive F P.e R.matter

lemma area (h : F.Oriented) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    ray S x s = h.measure (pt x) * P.radius (F.φ x) (s / R.scale (pt x)) := by
  obtain ⟨w,hw⟩ := represents x
  rw [time_eq _ hw] at hs
  have hx : skyPt w = x := sph_ext hw
  subst x
  exact Geometry.ray_of_pullback _ h w hs _ (R.metric w s hs)

def initialSlope (S : Physical) (x : V3) : ℝ :=
  fderiv ℝ (fun p : ℝ × V3 => Real.sqrt (S.q p)) (0,x) (1,0)

lemma initialSlope_reg (S : Physical) : ContDiff ℝ 1 (initialSlope S) := by
  have h := S.q_C2.sqrt (fun z => (S.q_pos z).ne')
  exact ((h.fderiv_right (m := 1) (by norm_num)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

lemma initialSlope_deriv (S : Physical) (x : Sph) :
    HasDerivAt (ray S x) (initialSlope S (pt x)) 0 := by
  have h := S.q_C2.sqrt (fun z => (S.q_pos z).ne')
  have hh := ((h.differentiable (by norm_num) (0,pt x)).hasFDerivAt).comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ (pt x)))
  exact hh

lemma initialSlope_bound (S : Physical) (x : Sph) : 1 ≤ initialSlope S (pt x) := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp (initialSlope_deriv S x)).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (time_pos S x)] with t ht'
  have h : ray S x 0 ≤ ray S x t - t := (ray_trapped S x (Ioo_subset_Icc_self ht')).1
  rw [slope_def_field,sub_zero]
  exact (one_le_div ht'.1).mpr (by linarith)

lemma speed_eq (h : F.Oriented) (x : Sph) :
    P.speed (F.φ x) = R.scale (pt x) * initialSlope S (pt x) / h.measure (pt x) := by
  have ha := R.positive x
  have hk := h.measure_pos x
  have ht := time_pos S x
  have hu := uniqueDiffOn_Icc ht 0 (left_mem_Icc.mpr ht.le)
  have hv : HasDerivAt (P.radius (F.φ x)) (P.speed (F.φ x)) (0 / R.scale (pt x)) := by
    rw [zero_div]
    exact (P.initial _).hasDerivAt
  have hd := ((hv.comp 0 ((hasDerivAt_id' 0).div_const (R.scale (pt x)))).const_mul
    (h.measure (pt x))).hasDerivWithinAt (s := Icc 0 (time S x))
  have hh := (hd.congr (f₁ := ray S x) (fun _ hs => R.area h x hs)
    (R.area h x (left_mem_Icc.mpr ht.le))).derivWithin hu
  rw [(initialSlope_deriv S x).hasDerivWithinAt.derivWithin hu] at hh
  rw [hh]
  field_simp

include R in
lemma speed_pos (h : F.Oriented) (x : Sph) :
    0 < P.speed (F.φ x) := by
  rw [R.speed_eq h x]
  exact div_pos (mul_pos (R.positive x) (zero_lt_one.trans_le (initialSlope_bound _ _)))
    (h.measure_pos _)

include R in
lemma positive_speed (h : F.Oriented) (y : Sph) : 0 < P.speed y := by
  simpa only [Homeomorph.apply_symm_apply] using R.speed_pos h (F.φ.symm y)

include R in
lemma speed_smooth (h : F.Oriented) :
    ∃ d : V3 → ℝ, ContDiff ℝ 1 d ∧ ∀ y : Sph, d (pt y) = P.speed y := by
  let k := R.scale * initialSlope S / h.measure
  have hk (x : Sph) : ContDiffAt ℝ 1 k (pt x) :=
    (R.smooth.mul (initialSlope_reg S)).contDiffAt.div h.measure_regular.contDiffAt
      (h.measure_pos _).ne'
  have hc (x : Sph) : ContDiffAt ℝ 1 (k ∘ F.G) (pt x) := by
    refine ContDiffAt.comp _ ?_ ((F.gC _).of_le (by norm_num))
    rw [F.g_eq]
    exact hk _
  obtain ⟨d,hd,he⟩ := smooth_extension hc
  refine ⟨d,hd,fun x => ?_⟩
  rw [he,Function.comp_apply,F.g_eq]
  have hv := R.speed_eq h (F.φ.symm x)
  rw [Homeomorph.apply_symm_apply] at hv
  exact hv.symm

end Restriction

/-- A differentiable extension of the initial speed on the sky.
Such an extension is obtained from any one finite strip. -/
structure InitialGauge (P : Sheet) where
  d : V3 → ℝ
  smooth : ContDiff ℝ 1 d
  positive : ∀ x : Sph, 0 < d (pt x)
  speed_eq : ∀ x : Sph, d (pt x) = P.speed x

def Restriction.initialGauge {P : Sheet} {S : Physical} {F : Diffeo}
    (R : P.Restriction S F) (h : F.Oriented) : P.InitialGauge where
  d := (R.speed_smooth h).choose
  smooth := (R.speed_smooth h).choose_spec.1
  positive x := by
    rw [(R.speed_smooth h).choose_spec.2]
    exact R.positive_speed h x
  speed_eq := (R.speed_smooth h).choose_spec.2

end Sheet

namespace Exhaustion
variable {A : Data} {B : A.Atlas} {a : ℝ} (D : Exhaustion B a)
  (O : Observer) (G : A.GeneratorFlow 1)

/-- The original terminal sky mapped to generator endpoints in the
limiting observer's sky. -/
def rawLabels (n : ℕ) : Diffeo :=
  ((celestial O).comp (G.backward (D.z n))).comp (D.chart n).diffeo.symm

lemma rawLabels_oriented (n : ℕ) : (D.rawLabels O G n).Oriented :=
  ((celestial_oriented O).comp (G.oriented _)).comp (D.chart n).oriented.symm

lemma rawLabels_comp (n : ℕ) :
    (D.rawLabels O G n).comp (celestial O).symm = D.labels O G n := rfl

/-- The same sheet in the affine parameter provided by the geometry,
before applying finite observer changes. -/
abbrev OnSheet (P : Sheet) :=
  ∀ n : ℕ, P.Restriction (D.sheet n) (D.rawLabels O G n)

variable {D O G} {P : Sheet}

def OnSheet.boosted (H : D.OnSheet O G P) (n : ℕ) :
    P.Restriction (D.boosted O n) (D.labels O G n) :=
  (H n).boost O

def OnSheet.initialGauge (H : D.OnSheet O G P) : P.InitialGauge :=
  (H 0).initialGauge (D.rawLabels_oriented O G 0)

end Exhaustion
end Rest

end NullPenrose.Uniformization.FG
end
