module

public import NullPenrose.Uniformization.SobolevSpace

/-!
# Comparison with the ordinary Sobolev norm

The first-order graph used for multiplication stores a continuous
representative in the supremum norm. Equivalently one can complete
smooth traces in the product of four ordinary `Lp` spaces. Morrey's
estimate forces the traces of every Cauchy sequence in that product
to converge uniformly and determines the continuous representative.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function Metric
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon

lemma sky_full : skyMeasure.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩ h
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have h' := measure_mono_null hs h
  exact (cap_area_pos x hr).ne' (by rw [Measure.real, h', ENNReal.toReal_zero])

variable {p : Index} {f : SF} {d : Derivatives p}

lemma includeC_injective (p : Index) : Injective (includeC p (E := ℝ)) := by
  let _ := sky_full
  exact ContinuousMap.toLp_injective skyMeasure

lemma graphCost_pos (p : Index) : 0 < 1 + 2 * morreyCost p := by
  have := morreyCost_pos p
  positivity

lemma Graph.sup_bound (h : Graph p f d) : ‖f‖ ≤ ‖includeC p f‖ + 2 * morreyCost p * ‖d‖ := by
  have hm := morreyCost_pos p
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set Sph).Nonempty from ⟨north, mem_univ _⟩) f.continuous.norm.continuousOn
  have hx' : ‖f x‖ ≤ ‖includeC p f‖ := by
    have hp := pos p
    have hi : Integrable (fun y => ‖f y‖ ^ p.val) skyMeasure := int_power f.continuous.norm hp.le
    have hb := integral_mono (integrable_const (‖f x‖ ^ p.val)) hi
      (fun y => Real.rpow_le_rpow (norm_nonneg _) (hx (mem_univ y)) hp.le)
    rw [integral_const, probReal_univ, one_smul] at hb
    rw [norm_includeC]
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hb (by positivity : 0 ≤ 1/p.val))
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
  have h₂ : ‖(y:Fit.E3) - x‖ ^ (alpha p).val ≤ 2 := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_two y x)
      (exponent_pos (alpha p)).le).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (alpha p).property.2.le
  refine (norm_le_norm_sub_add (f y) (f x)).trans ?_
  rw [add_comm]
  exact add_le_add hx' ((h.holder y x).trans
    ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring)))

lemma Graph.norm_bound (h : Graph p f d) :
    ‖f‖ + ‖d‖ ≤ (1 + 2 * morreyCost p) * (‖includeC p f‖ + ‖d‖) := by
  nlinarith [h.sup_bound, mul_nonneg (morreyCost_pos p).le (norm_nonneg (includeC p f))]

/-- The usual Sobolev graph in which all four components are in `Lp`. -/
def LpGraph (p : Index) (u : Space p ℝ) (d : Derivatives p) : Prop :=
  (u,d) ∈ closure (range fun F : Smooth => (includeC p F.sf, gradient p F.c1))

lemma Graph.lp (h : Graph p f d) : LpGraph p (includeC p f) d := by
  obtain ⟨F, hF⟩ := h.approximate
  have hl := (((includeC p).continuous.tendsto _).comp hF.fst_nhds).prodMk_nhds hF.snd_nhds
  exact isClosed_closure.mem_of_tendsto hl (.of_forall fun n => subset_closure ⟨F n, rfl⟩)

lemma cauchy_sup {F : ℕ → Smooth} (hf : CauchySeq fun n => includeC p (F n).sf)
    (hd : CauchySeq fun n => gradient p (F n).c1) :
    CauchySeq fun n => (F n).sf := by
  let C := 1 + 2 * morreyCost p
  have hc : 0 < C := graphCost_pos p
  rw [Metric.cauchySeq_iff] at hf hd ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hf (ε/2/C) (by positivity)
  obtain ⟨M, hM⟩ := hd (ε/2/C) (by positivity)
  refine ⟨max N M, fun n hn m hm => ?_⟩
  have h₁ := (lt_div_iff₀' hc).mp (hN n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm))
  have h₂ := (lt_div_iff₀' hc).mp (hM n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm))
  have h := ((graph_smooth p (F n)).sub (graph_smooth p (F m))).norm_bound
  rw [map_sub] at h
  rw [dist_eq_norm] at h₁ h₂ ⊢
  unfold C at *
  linarith [norm_nonneg (gradient p (F n).c1 - gradient p (F m).c1)]

theorem LpGraph.representative {u : Space p ℝ} (h : LpGraph p u d) :
    ∃! f : SF, includeC p f = u ∧ Graph p f d := by
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp h
  choose F hF using hw
  have h₁ : Tendsto (fun n => includeC p (F n).sf) atTop (𝓝 u) :=
    ht.fst_nhds.congr' (.of_forall fun n => (congrArg Prod.fst (hF n)).symm)
  have h₂ : Tendsto (fun n => gradient p (F n).c1) atTop (𝓝 d) :=
    ht.snd_nhds.congr' (.of_forall fun n => (congrArg Prod.snd (hF n)).symm)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchy_sup h₁.cauchySeq h₂.cauchySeq)
  have h₃ : includeC p g = u := tendsto_nhds_unique
    (((includeC p).continuous.tendsto _).comp hg) h₁
  refine ⟨g, ⟨h₃, ?_⟩, fun v hv => includeC_injective p (hv.1.trans h₃.symm)⟩
  exact (graph_closed p).mem_of_tendsto (hg.prodMk_nhds h₂)
    (.of_forall fun n => graph_smooth p (F n))

theorem graph_iff_lp : Graph p f d ↔ LpGraph p (includeC p f) d := by
  refine ⟨Graph.lp, fun h => ?_⟩
  obtain ⟨g, ⟨hg, hg'⟩, _⟩ := h.representative
  rwa [← includeC_injective p hg]

end

end NullPenrose.Uniformization.Sobolev