module

public import NullPenrose.Uniformization.BondiSpacetimeTraces

/-!
# Canonical smooth Bondi data on a smaller collar

Use radial projection off the angular origin and a smooth transition
inside the initial cut. The curvature contractions of the spacetime
metric furnish all six luminosity fields without an extension hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff

namespace Sachs
namespace Metric
namespace Canonical


open Real

variable {M : Metric} {a b r : ℝ}

def keep (a b r : ℝ) :=
  let c := smoothTransition ((r-a)/(b-a))
  c*r+(1-c)*b

lemma keep_smooth (a b : ℝ) : ContDiff ℝ ∞ (keep a b) := by
  have h : ContDiff ℝ ∞ (fun r => smoothTransition ((r-a)/(b-a))) :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact (h.mul contDiff_id).add ((contDiff_const.sub h).mul contDiff_const)

lemma keep_eq (hab : a < b) (hbr : b ≤ r) : keep a b r = r := by
  have he : 1 ≤ (r-a)/(b-a) :=
    (one_le_div (by linarith : 0 < b-a)).mpr (by linarith)
  simp only [keep,smoothTransition.one_of_one_le he,one_mul,sub_self,zero_mul,add_zero]

lemma keep_gt (hab : a < b) (r : ℝ) : a < keep a b r := by
  rcases le_or_gt r a with hr|hr
  · have he : (r-a)/(b-a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simpa only [keep,smoothTransition.zero_of_nonpos he,zero_mul,sub_zero,one_mul,zero_add] using hab
  by_cases h : b ≤ r
  · rwa [keep_eq hab h]
  have he := smoothTransition.le_one ((r-a)/(b-a))
  dsimp only [keep]
  nlinarith

def adapted (a b : ℝ) (z : ℝ × V3) : Event := (keep a b z.1,0,nrm z.2)

def restrict (a b : ℝ) (F : Event → ℝ) (z : ℝ × V3) :=
  cutoff z.2 * F (adapted a b z)

lemma restrict_eq (hab : a < b) (F : Event → ℝ) (hr : b ≤ r) (x : Sph) :
    restrict a b F (r,pt x) = F (point r x) := by
  simp only [restrict,adapted,keep_eq hab hr,nrm_of_unit (pt_dot_self x),
    cutoff_of_unit (pt_dot_self x),one_mul,point]


lemma restrict_smooth (hab : a < b) (F : Event → ℝ)
    (hf : ∀ t > a, ∀ x : Sph, ContDiffAt ℝ ∞ F (point t x)) :
    ContDiff ℝ ∞ (restrict a b F) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ⬝ᵥ z.2 = 0
  · have hq : 4*(z.2 ⬝ᵥ z.2)-1 < 0 := by rw [hz]; norm_num
    have hc : Continuous (fun y : ℝ × V3 => 4*(y.2 ⬝ᵥ y.2)-1) :=
      (continuous_const.mul ((contDiff_dot_self (k := 0)).continuous.comp continuous_snd)).sub
        continuous_const
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(hc.tendsto z).eventually (gt_mem_nhds hq)] with y hy
    simp only [restrict,cutoff,smoothTransition.zero_of_nonpos hy.le,zero_mul]
  have hg := hf _ (keep_gt hab z.1) (radialSph z.2)
  have ht : adapted a b z = point (keep a b z.1) (radialSph z.2) := by
    rw [point,pt_radialSph hz]
    rfl
  rw [←ht] at hg
  exact (contDiff_cutoff.contDiffAt.comp z contDiffAt_snd).mul
    (hg.comp z (((keep_smooth a b).contDiffAt.comp z contDiffAt_fst).prodMk
      (contDiffAt_const.prodMk ((contDiffAt_nrm hz).comp z contDiffAt_snd))))


variable (h : M.Regular a) (hab : a < b)

def coeff (hab : a < b) (F : Event → ℝ)
    (hf : ∀ t > a, ∀ x : Sph, ContDiffAt ℝ ∞ F (point t x)) : Coeff :=
  ⟨restrict a b F,restrict_smooth hab F hf⟩

def traces (h : M.Regular a) (hab : a < b) : Fields where
  g := M.slice
  w i := coeff hab (connection M i) (fun _ ht x => connection_smooth (h.cut ht x) i)
  pressure := coeff hab (pressure M) (fun _ ht x => pressure_smooth (h.cut ht x))
  j := coeff hab (fun z => ricciLL M z / 2) (fun _ ht x => (ricciLL_smooth (h.cut ht x)).div_const 2)
  e := coeff hab (einsteinLN M) (fun _ ht x => einsteinLN_smooth (h.cut ht x))
  J i := coeff hab (ricciLA M i) (fun _ ht x => ricciLA_smooth (h.cut ht x) i)

lemma shrink (h : M.Regular a) (hab : a ≤ b) : M.Regular b :=
  ⟨h.start.trans_le hab,fun r hr => h.collar r (hab.trans_lt hr)⟩

/-- Smooth spacetime representatives exist above any radius b in the
regular collar. In particular b may be chosen below the entire initial graph. -/
theorem restriction : M.Restriction (traces h hab) b := by
  refine ⟨shrink h hab.le,rfl,?_,?_,?_,?_,?_⟩
  · intro r hr x i
    exact restrict_eq hab (connection M i) hr.le x
  · intro r hr x
    exact (restrict_eq hab _ hr.le x).trans (pressure_eq M r x)
  · intro r hr x
    change 2 * restrict a b (fun y => ricciLL M y / 2) (r,pt x) = _
    rw [restrict_eq hab _ hr.le x,ricciLL_eq (h.cut (hab.trans hr) x),mul_div_cancel₀ _ two_ne_zero]
  · intro r hr x i
    exact (restrict_eq hab _ hr.le x).trans (ricciLA_eq (h.cut (hab.trans hr) x) i)
  intro r hr x
  exact (restrict_eq hab _ hr.le x).trans (einsteinLN_eq (h.cut (hab.trans hr) x))


lemma lower_radius {R : V3 → ℝ} (hR : Continuous R) (ha : ∀ x : Sph, a < R (pt x)) :
    ∃ b, a < b ∧ ∀ x : Sph, b < R (pt x) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set Sph).Nonempty from ⟨north,mem_univ _⟩)
    (hR.comp continuous_pt).continuousOn
  obtain ⟨b,hb,hbr⟩ := exists_between (ha x)
  exact ⟨b,hb,fun y => hbr.trans_le (hx (mem_univ y))⟩

include h in
theorem below_graph {R : V3 → ℝ} (hR : Continuous R) (ha : ∀ x : Sph, a < R (pt x)) :
    ∃ b, a < b ∧ (∀ x : Sph, b < R (pt x)) ∧ ∃ X : Fields, M.Restriction X b := by
  obtain ⟨b,hb,hbr⟩ := lower_radius hR ha
  exact ⟨b,hb,hbr,_,restriction h hb⟩

lemma dominant {M : Metric} (hd : M.Dominant a) (hab : a ≤ b) : M.Dominant b :=
  ⟨fun _ h => hd.causal _ (hab.trans_lt h),fun _ h => hd.future _ (hab.trans_lt h)⟩

/-- Every occurrence of a smooth representative in a luminosity equation
agrees above the larger of the two radii. -/
lemma compatible {M : Metric} {X Y : Fields} (hX : M.Restriction X a) (hY : M.Restriction Y b)
    (ha : a < r) (hb : b < r) (x : Sph) :
    X.g = Y.g ∧ (∀ i, (X.w i).atPoint r x = (Y.w i).atPoint r x) ∧
      X.pressure.atPoint r x = Y.pressure.atPoint r x ∧
      X.j.atPoint r x = Y.j.atPoint r x ∧ X.e.atPoint r x = Y.e.atPoint r x ∧
      ∀ i, (X.J i).atPoint r x = (Y.J i).atPoint r x := by
  refine ⟨hX.metric.trans hY.metric.symm,
    fun i => (hX.connection _ ha x i).trans (hY.connection _ hb x i).symm,
    (hX.pressure _ ha x).trans (hY.pressure _ hb x).symm,?_,
    (hX.incoming _ ha x).trans (hY.incoming _ hb x).symm,
    fun i => (hX.mixed _ ha x i).trans (hY.mixed _ hb x i).symm⟩
  exact mul_left_cancel₀ two_ne_zero ((hX.outgoing _ ha x).trans (hY.outgoing _ hb x).symm)

end Canonical
end Metric
end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
