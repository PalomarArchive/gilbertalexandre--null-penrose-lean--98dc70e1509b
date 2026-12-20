module

public import NullPenrose.Uniformization.GlobalPrimitive

/-!
# Extending planar coefficients over the omitted pole

A coefficient constant off a compact set on the stereographic plane
extends with all its derivatives to the omitted pole. The radial
cutoff yields a global ambient extension.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Bornology
open CK.Chart (point point_unit)

lemma away_iff {x : V3} (hx : x ⬝ᵥ x = 1) : away x ↔ x ≠ pt north := by
  constructor
  · intro ha he
    apply ha
    rw [he,show pt north = ![0,0,1] from north_coe]
    norm_num
  intro hn
  let y : Sph := ⟨CK.lift x,mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one hx)⟩
  have hy : y ≠ north := fun h => hn (congrArg pt h)
  obtain ⟨z,hz⟩ := Chart.chart_covers hy
  rw [← show point z = x from hz]
  exact point_away _

lemma label_far {P : ℂ → Prop} (h : ∀ᶠ z in cobounded ℂ, P z) :
    ∀ᶠ x : V3 in 𝓝 (pt north), ∀ z, point z = x → P z := by
  rw [Metric.cobounded_eq_cocompact] at h
  obtain ⟨K,hK,hP⟩ := mem_cocompact.mp h
  have hn : pt north ∈ (point '' K)ᶜ := by
    rintro ⟨z,_,he⟩
    exact ((away_iff (point_unit z)).mp (point_away z)) he
  filter_upwards [(hK.image point_smooth.continuous).isClosed.isOpen_compl.mem_nhds hn]
    with x hx
  exact fun z he => hP (show z ∈ Kᶜ from fun hz => hx ⟨z,hz,he⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
def fill (a : E) (f : ℂ → E) : V3 → E :=
  ambient (fun x => if away (pt x) then f (label (pt x)) else a)

lemma fill_away {x : V3} (hx : x ⬝ᵥ x = 1) (ha : away x) (a : E) (f : ℂ → E) :
    fill a f x = f (label x) := by
  let y : Sph := ⟨CK.lift x,mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one hx)⟩
  change fill a f (pt y) = f (label (pt y))
  rw [fill,ambient_pt,ite_eq_left (show away (pt y) from ha)]

lemma fill_point (a : E) (f : ℂ → E) (z : ℂ) : fill a f (point z) = f z := by
  rw [fill_away (point_unit z) (point_away z),label_point]

lemma fill_north (a : E) (f : ℂ → E) : fill a f (pt north) = a := by
  rw [fill,ambient_pt,ite_eq_right (by rw [away_iff (pt_dot_self _)]; simp)]


theorem fill_smooth {k : ℕ} {f : ℂ → E} {a : E} (hf : ContDiff ℝ k f)
    (he : ∀ᶠ z in cobounded ℂ, f z = a) : ContDiff ℝ k (fill a f) := by
  unfold fill
  apply ambient_smooth
  intro x hx
  have hd : ContDiffAt ℝ k nrm x := contDiffAt_nrm hx
  have hn : ∀ᶠ y in 𝓝 x, y ⬝ᵥ y ≠ 0 :=
    (contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_ne hx
  by_cases ha : away (nrm x)
  · have hs := (label_smooth ha).of_le (show (k:WithTop ℕ∞) ≤ ∞ by simp)
    refine (hf.contDiffAt.comp x (hs.comp x hd)).congr_of_eventuallyEq ?_
    filter_upwards [hn,hd.continuousAt.eventually (away_open.mem_nhds ha)] with y hy hy'
    have he' : away (pt (radialSph y)) := by rw [pt_radialSph hy]; exact hy'
    rw [ite_eq_left he',pt_radialSph hy]
    rfl
  · have hp : nrm x = pt north := not_ne_iff.mp ((away_iff (nrm_dot_self hx)).not.mp ha)
    have ht := hd.continuousAt.tendsto
    rw [hp] at ht
    refine (contDiffAt_const (c := a)).congr_of_eventuallyEq ?_
    filter_upwards [hn,ht.eventually (label_far he)] with y hy hy'
    simp only [pt_radialSph hy]
    split
    · rename_i hc
      rw [pt_radialSph hy] at hc
      exact hy' _ (point_label (nrm_dot_self hy) hc)
    · rfl

end

end NullPenrose.Uniformization.Global
