module

public import NullPenrose.ShearedComplete.D3HomotopyRange
public import NullPenrose.ShearedComplete.D3HomotopyBase
public import NullPenrose.ShearedComplete.D3CompactHomotopy

/-!
# Continuation from the round field without truncating the fitting map

The open subcritical region is convex in the scale and the continuous
field. The a priori bounds remove all fixed points from its boundary,
so the Leray–Schauder continuation theorem applies directly.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set
open scoped ContDiff


open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open NullPenrose.SphereGreenOperator NullPenrose.Matrix2x2
open Function

noncomputable section

set_option maxHeartbeats 600000


def box (l A B : ℝ) : Set State :=
  {z | z.1 ∈ Ioo l A ∧ ‖z.2‖ < B * z.1}

variable {l A B : ℝ}

theorem open_box : IsOpen (box l A B) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.norm (continuous_const.mul continuous_fst))

theorem closed_box : closure (box l A B) ⊆
    {z : State | z.1 ∈ Icc l A ∧ ‖z.2‖ ≤ B * z.1} :=
  closure_minimal (fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2.le⟩)
    ((isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst)))

theorem convex_box : Convex ℝ (box l A B) := by
  intro x hx y hy a b ha hb he
  refine ⟨(convex_Ioo l A) hx.1 hy.1 ha hb he,?_⟩
  have hs : a * (‖x.2‖ - B*x.1) + b * (‖y.2‖ - B*y.1) < 0 :=
    (convex_Iio (0:ℝ)) (sub_neg.mpr hx.2) (sub_neg.mpr hy.2) ha hb he
  change ‖a • x.2 + b • y.2‖ < B*(a*x.1 + b*y.1)
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  linarith

theorem bounded_box (hl : 0 < l) (hb : 0 < B) : Bornology.IsBounded (box l A B) := by
  apply (Metric.isBounded_closedBall (x := (0:State)) (r := max A (B*A))).subset
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,
    Real.norm_of_nonneg (hl.trans hz.1.1).le]
  exact max_le_max hz.1.2.le (hz.2.le.trans (mul_le_mul_of_nonneg_left hz.1.2.le hb.le))

variable (S : SkyInput)

theorem compact_box (hl : 0 < l) (hsub : B^2 < 1 / peak uncharged) :
    closure (box l A B) ⊆ admissible uncharged ∧
      ∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (hom S t) (closure (box l A B)) K := by
  obtain ⟨K,hK,h⟩ := compact_subcritical (A := A) S hl (sq_nonneg _) hsub
  have he (t) (ht : t ∈ Icc (0 : ℝ) 1) (z : State) (hz : z ∈ closure (box l A B)) :
      z ∈ admissible uncharged ∧ hom S t z ∈ K := by
    obtain ⟨ha,hb⟩ := closed_box hz
    refine h _ ht _ ha fun x => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((z.2.norm_coe_le_norm x).trans hb) 2
  exact ⟨fun z hz => (he _ (left_mem_Icc.mpr zero_le_one) z hz).1,
    K,hK,fun t ht z hz => (he t ht z hz).2⟩

/-- A single convex region works for the whole homotopy. -/
theorem isolating :
    ∃ O : Set State, IsOpen O ∧ Bornology.IsBounded O ∧ Convex ℝ O ∧ center S ∈ O ∧
      closure O ⊆ admissible uncharged ∧
      (∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (hom S t) (closure O) K) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ admissible uncharged, hom S t z = z → z ∈ O := by
  obtain ⟨F⟩ := exists_centered S
  obtain ⟨A,r,ha,hr,hr',hh⟩ := F.uniform_range
  obtain ⟨b,hb,hb'⟩ := exists_between hr'
  have hp := hr.trans hb
  have hs := Real.sqrt_pos.mpr hp
  have hl := half_pos (mean_positive S)
  have hu := half_lt_self (mean_positive S)
  have hd : (Real.sqrt b)^2 < 1 / peak uncharged := by rwa [Real.sq_sqrt hp.le]
  obtain ⟨ho,hk⟩ := compact_box (A := A) S hl hd
  refine ⟨box (mean S.u/2) A (Real.sqrt b),open_box,bounded_box hl hs,convex_box,
    ⟨⟨hu,ha⟩,?_⟩,ho,hk,fun t ht z hz hf => ?_⟩
  · change ‖(0:Fld)‖ < Real.sqrt b * mean S.u
    rw [norm_zero]
    exact mul_pos hs (mean_positive S)
  obtain ⟨hm,hq⟩ := hh t ht z hz hf
  have hpos := (mean_positive S).trans_le hm.1
  refine ⟨⟨hu.trans_le hm.1,hm.2⟩,(sq_lt_sq₀ (norm_nonneg _) (mul_pos hs hpos).le).mp ?_⟩
  rw [mul_pow,Real.sq_sqrt hp.le]
  exact hq.trans_lt (mul_lt_mul_of_pos_right hb (sq_pos_of_pos hpos))

/-- The index-one continuation argument applies simultaneously to all
intermediate times.  Essentiality also allows any compact modification
of the map that is unchanged on the boundary. -/
theorem essential :
    ∃ O : Set State, IsOpen O ∧ Bornology.IsBounded O ∧ Convex ℝ O ∧ center S ∈ O ∧
      closure O ⊆ admissible uncharged ∧
      ∀ t ∈ Icc (0:ℝ) 1, Degree.IsCompactMapOn (hom S t) (closure O) ∧
        Degree.IsEssential O (hom S t) := by
  obtain ⟨O,ho,hb,hc,hx,hd,⟨K,hK,hk⟩,hh⟩ := isolating S
  have hbd (t) (ht : t ∈ Icc (0:ℝ) 1) (z) (hz : z ∈ frontier O) : hom S t z ≠ z :=
    fun hf => Degree.not_mem_of_mem_frontier ho hz (hh t ht z (hd hz.1) hf)
  have hmap (t) (ht : t ∈ Icc (0:ℝ) 1) :
      Degree.IsCompactMapOn (hom S t) (closure O) :=
    ⟨(hom_contDiff S).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun z => (t,z)) (closure O) (univ ×ˢ admissible uncharged)
        from fun _ hz => ⟨mem_univ _,hd hz⟩),K,hK,hk t ht⟩
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hess := Degree.isEssential_of_unique_fixedPoint ho hb hx (hc.starConvex hx)
    (hmap 0 h₀) (center_fixed S) (fun _ hz => center_unique S (hd (subset_closure hz)))
      (hbd _ h₀) (hom_derivative S)
  refine ⟨O,ho,hb,hc,hx,hd,fun t ht => ⟨hmap t ht,?_⟩⟩
  have hm (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : s*t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1,(mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
  have he : Degree.IsEssential O (hom S (1*t)) := by
    apply Degree.IsEssential.of_homotopy (H := fun s => hom S (s*t))
    · exact (hom_contDiff S).continuousOn.comp
        ((continuous_fst.mul continuous_const).prodMk continuous_snd).continuousOn
        (show MapsTo (fun p : ℝ × State => (p.1*t,p.2)) (Icc 0 1 ×ˢ closure O)
          (univ ×ˢ admissible uncharged) from fun _ hz => ⟨mem_univ _,hd hz.2⟩)
    · exact ⟨K,hK,fun s hs => hk _ (hm s hs)⟩
    · exact fun s hs => hbd _ (hm s hs)
    · rwa [zero_mul]
  rwa [one_mul] at he

theorem continued (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ z ∈ admissible uncharged, hom S t z = z := by
  obtain ⟨O,_,_,_,_,hd,he⟩ := essential S
  obtain ⟨z,hz,hf⟩ := (he t ht).2.exists_fixedPoint (he t ht).1
  exact ⟨z,hd (subset_closure hz),hf⟩

/-- Direct construction of a fit via continuation of the untruncated
moments. The prescribed complex shift agrees with the mean-normalized
operator at the resulting solution. -/
theorem fit (S : Layered) :
    ∃ Z : Test uncharged, S.toComplete.Matched Z (shift S 1 (stateOf Z)) := by
  obtain ⟨z,hz,hf⟩ := continued S 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨Z,rfl,hm⟩ := (fixed_iff_matched S hz).mp hf
  exact ⟨Z,hm⟩

end

end NullPenrose.ShearedFit.RN.BanachFit
