module

public import NullPenrose.Uniformization.BondiBoostedGauge

/-!
# Global extension of the complete affine levels

The implicit chart is strictly increasing and escapes to infinity.
Near and above the first cut we invert the actual chart. At earlier
times we smoothly saturate the input above the chart value at
luminosity radius zero. This produces an everywhere positive smooth
representative without changing the complete sheet or its jets.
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

namespace Affine
namespace Gauge
variable (D : Gauge)

def margin (x : V3) := -D.coord (0,x)

lemma origin_zero (x : V3) : D.coord (D.origin x,x) = 0 :=
  (D.coord_eq (x := x) (r := D.origin x) le_rfl).trans ((D.rays x).coordinate_zero)

lemma margin_pos (x : V3) : 0 < D.margin x := by
  have he := D.coord_strict x (D.positive x)
  dsimp only at he
  rw [D.origin_zero] at he
  exact neg_pos.mpr he

def trim (z : Base3) := D.margin z.2 * (Fid (1 + z.1 / D.margin z.2) - 1)

lemma above (z : Base3) : D.coord (0,z.2) < D.trim z := by
  unfold trim
  have hp := mul_pos (D.margin_pos z.2) (Fid_pos (1 + z.1 / D.margin z.2))
  have he : D.coord (0,z.2) = -D.margin z.2 := (neg_neg _).symm
  rw [he]
  linarith

lemma trim_eq {z : Base3} (hz : 0 ≤ z.1) : D.trim z = z.1 := by
  have hp := D.margin_pos z.2
  rw [trim,Fid_eq (by linarith [div_nonneg hz hp.le]),add_sub_cancel_left,
    mul_div_cancel₀ _ hp.ne']

def adjusted (z : Base3) := (D.trim z,z.2)

lemma trim_smooth (hc : ContDiff ℝ 4 D.chart) : ContDiff ℝ 4 D.trim := by
  have hd : ContDiff ℝ 4 D.coord := hc.fst
  have hm : ContDiff ℝ 4 D.margin := (hd.comp (contDiff_const.prodMk contDiff_id)).neg
  have hi : ContDiff ℝ 4 (fun z : Base3 => D.margin z.2) := hm.comp contDiff_snd
  have ht : ContDiff ℝ 4 (fun z : Base3 => 1 + z.1 / D.margin z.2) :=
    contDiff_const.add (contDiff_fst.div hi (fun z => (D.margin_pos z.2).ne'))
  exact hi.mul (((smooth_Fid (k := 4)).comp ht).sub contDiff_const)

lemma coord_unbounded (x : V3) : Tendsto (fun r => D.coord (r,x)) atTop atTop := by
  refine (D.rays x).coordinate_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop (D.origin x)] with r hr
  exact (D.coord_eq hr).symm

lemma adjusted_range (z : Base3) : D.adjusted z ∈ Set.range D.chart := by
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop 0).and
    ((D.coord_unbounded z.2).eventually (eventually_ge_atTop (D.trim z)))).exists
  have hc : Continuous (fun t => D.coord (t,z.2)) :=
    D.coord_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hr hc.continuousOn
    (show D.trim z ∈ Icc (D.coord (0,z.2)) (D.coord (r,z.2)) from ⟨(D.above z).le,he⟩)
  exact ⟨(t,z.2),Prod.ext ht rfl⟩

def extension (z : Base3) := (D.adjusted_range z).choose

lemma extension_eq (z : Base3) : D.chart (D.extension z) = D.adjusted z :=
  (D.adjusted_range z).choose_spec

lemma extension_snd (z : Base3) : (D.extension z).2 = z.2 :=
  show (D.chart (D.extension z)).2 = (D.adjusted z).2 from
    congrArg Prod.snd (D.extension_eq z)

lemma extension_smooth (hc : ContDiff ℝ 4 D.chart) : ContDiff ℝ 4 D.extension := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hd : HasFDerivAt D.chart (D.linearization (D.extension z) : Base3 →L[ℝ] Base3)
      (D.extension z) := (D.chart_smooth.differentiable (by norm_num) _).hasFDerivAt
  have hL : ∃ g : Base3 → Base3, ContDiffAt ℝ 4 g (D.adjusted z) ∧
      ∀ᶠ y in 𝓝 (D.adjusted z), D.chart (g y) = y := by
    rw [← D.extension_eq z]
    have ha := hc.contDiffAt (x := D.extension z)
    exact ⟨_, ha.to_localInverse hd (by norm_num),
      (ha.hasStrictFDerivAt hd (by norm_num)).eventually_right_inverse⟩
  obtain ⟨g,hg,he⟩ := hL
  have hi : ContDiff ℝ 4 D.adjusted := (D.trim_smooth hc).prodMk contDiff_snd
  refine (hg.comp z hi.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hi.continuous.tendsto z).eventually he] with y hy
  exact D.chart_injective ((D.extension_eq y).trans hy.symm)

def fullRadius (z : Base3) := (D.extension z).1

lemma full_chart (z : Base3) : D.coord (D.fullRadius z,z.2) = D.trim z := by
  have he : (D.fullRadius z,z.2) = D.extension z := Prod.ext rfl (D.extension_snd z).symm
  rw [he]
  exact congrArg Prod.fst (D.extension_eq z)

lemma full_positive (z : Base3) : 0 < D.fullRadius z := by
  have hh := D.above z
  rw [← D.full_chart z] at hh
  exact (D.coord_strict z.2).lt_iff_lt.mp hh

lemma full_smooth (hc : ContDiff ℝ 4 D.chart) : ContDiff ℝ 4 D.fullRadius :=
  (D.extension_smooth hc).fst

lemma full_eq {z : Base3} (hz : 0 ≤ z.1) : D.fullRadius z = D.R z.1 z.2 := by
  apply (D.coord_strict z.2).injective
  exact (D.full_chart z).trans ((D.trim_eq hz).trans (D.coord_radius hz z.2).symm)

def rawRadius (O : Observer) (z : Base3) := D.fullRadius z / O.f z.2

lemma raw_positive (O : Observer) (z : Base3) : 0 < D.rawRadius O z :=
  div_pos (D.full_positive z) (O.fpos _)

lemma raw_smooth (O : Observer) (hc : ContDiff ℝ 4 D.chart) :
    ContDiff ℝ 4 (D.rawRadius O) :=
  (D.full_smooth hc).div ((boost_smooth (k := 4) O).comp contDiff_snd)
    (fun z => (O.fpos z.2).ne')

lemma raw_eq (O : Observer) {z : Base3} (hz : 0 ≤ z.1) :
    D.rawRadius O z = D.tilted O z.1 z.2 := by
  rw [rawRadius,D.full_eq hz]
  rfl

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
