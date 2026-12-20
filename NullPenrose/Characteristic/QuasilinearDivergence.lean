module

public import NullPenrose.Characteristic.QuasilinearSystem
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Spacetime divergence and cancellation across opposite faces

The four-dimensional box identity applies to periodic currents and to
fields cut off in the interior of a coordinate patch.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

open MeasureTheory

abbrev Four := Fin 4 → ℝ

def embed : Four →L[ℝ] Point :=
  (ContinuousLinearMap.proj 0).prod
    (ContinuousLinearMap.pi (fun i : Axis => ContinuousLinearMap.proj i.succ))

@[simp] theorem embed_apply (x : Four) : embed x = (x 0, fun i => x i.succ) := rfl

def packed (a : ℝ) (l : Space) : Four := Fin.cons a l

@[simp] theorem packed_zero (a : ℝ) (l : Space) : packed a l 0 = a := Fin.cons_zero _ _
@[simp] theorem packed_succ (a : ℝ) (l : Space) (j : Axis) : packed a l j.succ = l j :=
  Fin.cons_succ _ _ _

@[simp] theorem embed_time : embed (Pi.single 0 1) = (1,0) := by
  rw [embed_apply]
  exact Prod.ext (by simp) (by ext i; simp)

@[simp] theorem embed_space (i : Axis) :
    embed (Pi.single i.succ 1) = (0, Pi.single i 1) := by
  rw [embed_apply]
  exact Prod.ext (by simp) (by ext j; simp [Pi.single_apply])

variable {a b : ℝ} {l r x : Space}

theorem packed_mono (hab : a ≤ b) (hlr : l ≤ r) : packed a l ≤ packed b r := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using! hab
  | succ j => simpa using! hlr j

theorem embed_mem {x : Four} (hx : x ∈ Icc (packed a l) (packed b r)) :
    embed x ∈ Icc (a,l) (b,r) := by
  exact ⟨⟨by simpa using hx.1 0, fun i => by simpa using hx.1 i.succ⟩,
    ⟨by simpa using hx.2 0, fun i => by simpa using hx.2 i.succ⟩⟩

theorem embed_face (a : ℝ) (x : Space) :
    embed (Fin.insertNth (α := fun _ : Fin 4 => ℝ) 0 a x) = (a,x) := by
  refine Prod.ext (Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℝ) 0 a x) (funext fun j => ?_)
  change Fin.insertNth (α := fun _ : Fin 4 => ℝ) 0 a x j.succ = x j
  rw [← Fin.zero_succAbove j, Fin.insertNth_apply_succAbove]

theorem insert_other {i j : Fin 4} (h : j ≠ i) (a b : ℝ) (x : Space) :
    (i.insertNth (α := fun _ => ℝ) a x) j = i.insertNth (α := fun _ => ℝ) b x j := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem embed_side (j : Axis) (a b : ℝ) (x : Space) :
    let p := embed (j.succ.insertNth a x)
    embed (j.succ.insertNth b x) = (p.1, Function.update p.2 j b) := by
  refine Prod.ext (insert_other (Fin.succ_ne_zero j).symm b a x) (funext fun k => ?_)
  by_cases h : k = j
  · subst k
    simp only [Function.update_self]
    exact Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℝ) j.succ b x
  · simp only [Function.update_of_ne h]
    exact insert_other (Fin.succ_injective _ |>.ne h) b a x

theorem pointwise {f : Space → ℝ} (hl : ∀ i, l i < x i) (hr : ∀ i, x i < r i)
    (hf : ∀ y ∈ Icc l r, ContinuousAt f y) (hp : ∀ y ∈ Icc l r, 0 ≤ f y)
    (hi : (∫ y in Icc l r, f y) ≤ 0) : f x = 0 := by
  have hx : x ∈ Icc l r := ⟨fun i => (hl i).le, fun i => (hr i).le⟩
  by_contra hn
  have hpos := (hp _ hx).lt_of_ne (Ne.symm hn)
  have hm : Icc l r ∈ 𝓝 x := by
    have h₁ : ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ Icc (l i) (r i) :=
      eventually_all.mpr fun i => (continuous_apply i).continuousAt
        (Icc_mem_nhds (hl i) (hr i))
    exact h₁.mono fun y hy => ⟨fun i => (hy i).1, fun i => (hy i).2⟩
  have hs : Function.support f ∈ 𝓝 x :=
    ((hf x hx).eventually (lt_mem_nhds hpos)).mono fun _ hy => ne_of_gt hy
  have hi' : IntegrableOn f (Icc l r) :=
    ContinuousOn.integrableOn_compact isCompact_Icc fun y hy => (hf y hy).continuousWithinAt
  apply hi.not_gt
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Icc hp) hi').mpr
  rw [Measure.restrict_apply' measurableSet_Icc]
  exact volume.measure_pos_of_mem_nhds (inter_mem hs hm)

variable {e : Point → ℝ} {J : Axis → Point → ℝ}

def current (e : Point → ℝ) (J : Axis → Point → ℝ) (i : Fin 4) : Four → ℝ :=
  (Fin.cons (α := fun _ => Point → ℝ) e (fun j => -J j) i) ∘ embed

@[simp] theorem current_time : current e J 0 = e ∘ embed := by simp [current]

@[simp] theorem current_space (j : Axis) : current e J j.succ = (-J j) ∘ embed := by
  simp [current]

theorem current_regular {z : Four} (he : ContDiffAt ℝ 1 e (embed z))
    (hJ : ∀ i, ContDiffAt ℝ 1 (J i) (embed z)) :
    ∀ i, ContDiffAt ℝ 1 (current e J i) z := by
  refine Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩
  · rw [current_time]
    exact he.comp _ embed.contDiff.contDiffAt
  · rw [current_space]
    exact (hJ i).neg.comp _ embed.contDiff.contDiffAt

theorem current_divergence {z : Four} (he : ContDiffAt ℝ 1 e (embed z))
    (hJ : ∀ i, ContDiffAt ℝ 1 (J i) (embed z)) :
    (∑ i, fderiv ℝ (current e J i) z (Pi.single i 1)) =
      fderiv ℝ e (embed z) (1,0) - ∑ i, fderiv ℝ (J i) (embed z) (0,Pi.single i 1) := by
  rw [Fin.sum_univ_succ, current_time, fderiv_comp _ (he.differentiableAt one_ne_zero)
    embed.differentiableAt, embed.fderiv, ContinuousLinearMap.comp_apply, embed_time,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [current_space, fderiv_comp (g := -J i) _ ((hJ i).neg.differentiableAt one_ne_zero)
    embed.differentiableAt, embed.fderiv, ContinuousLinearMap.comp_apply, embed_space, fderiv_neg,
    neg_apply]

/-- Matching traces cancel every spatial boundary term. This covers both
periodic fluxes and currents with compact spatial support. -/
def Matches (J : Axis → Point → ℝ) (a b : ℝ) (l r : Space) : Prop :=
  ∀ j p, p ∈ Icc (a,l) (b,r) → p.2 j = l j →
    J j (p.1, Function.update p.2 j (r j)) = J j p

theorem boundary (hab : a ≤ b) (hlr : l ≤ r) (hJ : Matches J a b l r) :
    (∑ i : Fin 4,
      ((∫ z in Icc (packed a l ∘ i.succAbove) (packed b r ∘ i.succAbove),
          current e J i (i.insertNth (packed b r i) z)) -
         ∫ z in Icc (packed a l ∘ i.succAbove) (packed b r ∘ i.succAbove),
          current e J i (i.insertNth (packed a l i) z))) =
      (∫ y in Icc l r, e (b,y)) - ∫ y in Icc l r, e (a,y) := by
  rw [Fin.sum_univ_succ]
  have hzero : ∀ c : ℝ, ∀ w : Space, packed c w ∘ Fin.succAbove 0 = w :=
    fun c w => funext fun j => by simp
  rw [Finset.sum_eq_zero, add_zero]
  · simp only [hzero, current_time, Function.comp_apply, packed_zero, embed_face]
  · intro j _
    apply sub_eq_zero.mpr
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    let p := embed (j.succ.insertNth (packed a l j.succ) y)
    have hp : p ∈ Icc (a,l) (b,r) := by
      exact embed_mem (Fin.insertNth_mem_Icc.mpr
        ⟨⟨le_rfl, packed_mono hab hlr j.succ⟩, hy⟩)
    have hp' : p.2 j = l j := by
      exact (Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℝ)
        j.succ (packed a l j.succ) y).trans (packed_succ _ _ _)
    simp only [current_space, Function.comp_apply, Pi.neg_apply]
    rw [embed_side j (packed a l j.succ) (packed b r j.succ) y]
    exact congrArg Neg.neg (by simpa only [p, packed_succ] using hJ j p hp hp')

/-- Integrated one-sided divergence inequality on a compact spacetime box. -/
theorem box_monotone (hab : a ≤ b) (hlr : l ≤ r)
    (he : ∀ p ∈ Icc (a,l) (b,r), ContDiffAt ℝ 1 e p)
    (hJ : ∀ p ∈ Icc (a,l) (b,r), ∀ j, ContDiffAt ℝ 1 (J j) p)
    (hm : Matches J a b l r)
    (hd : ∀ p ∈ Icc (a,l) (b,r),
      fderiv ℝ e p (1,0) ≤ ∑ j, fderiv ℝ (J j) p (0,Pi.single j 1)) :
    (∫ y in Icc l r, e (b,y)) ≤ ∫ y in Icc l r, e (a,y) := by
  let L := packed a l
  let R := packed b r
  have hc : ∀ z ∈ Icc L R, ∀ i, ContDiffAt ℝ 1 (current e J i) z :=
    fun z hz => current_regular (he _ (embed_mem hz)) (hJ _ (embed_mem hz))
  have hi : IntegrableOn (fun z => ∑ i, fderiv ℝ (current e J i) z (Pi.single i 1))
      (Icc L R) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    refine continuousOn_finsetSum _ fun i _ z hz => ?_
    exact ((hc z hz i).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  have h := integral_divergence_of_hasFDerivAt_off_countable' L R (packed_mono hab hlr)
    (current e J) (fun i => fderiv ℝ (current e J i)) ∅ countable_empty
    (fun i z hz => (hc z hz i).continuousAt.continuousWithinAt) (by
      intro z hz i
      have h' : z ∈ Icc L R :=
        ⟨fun j => (hz.1 j (mem_univ _)).1.le, fun j => (hz.1 j (mem_univ _)).2.le⟩
      exact ((hc z h' i).differentiableAt one_ne_zero).hasFDerivAt) hi
  apply sub_nonpos.mp
  rw [← boundary hab hlr hm, ← h]
  apply setIntegral_nonpos measurableSet_Icc
  intro z hz
  rw [current_divergence (he _ (embed_mem hz)) (hJ _ (embed_mem hz))]
  exact sub_nonpos.mpr (hd _ (embed_mem hz))

/-- Zero incoming data and nonnegative energy force the final energy density
to vanish at every interior point. -/
theorem box_zero (hab : a ≤ b) (hl : ∀ i, l i < x i) (hr : ∀ i, x i < r i)
    (he : ∀ p ∈ Icc (a,l) (b,r), ContDiffAt ℝ 1 e p)
    (hJ : ∀ p ∈ Icc (a,l) (b,r), ∀ j, ContDiffAt ℝ 1 (J j) p)
    (hm : Matches J a b l r)
    (hd : ∀ p ∈ Icc (a,l) (b,r),
      fderiv ℝ e p (1,0) ≤ ∑ j, fderiv ℝ (J j) p (0,Pi.single j 1))
    (hp : ∀ y ∈ Icc l r, 0 ≤ e (b,y)) (h₀ : ∀ y ∈ Icc l r, e (a,y) = 0) :
    e (b,x) = 0 := by
  have hle : l ≤ r := fun i => (hl i).le.trans (hr i).le
  refine pointwise (f := fun y => e (b,y)) hl hr ?_ hp ?_
  · intro y hy
    exact (he (b,y) ⟨⟨hab,hy.1⟩, ⟨le_rfl,hy.2⟩⟩).continuousAt.comp
      (f := fun z => (b,z)) (continuousAt_const.prodMk_nhds continuousAt_id)
  · refine (box_monotone hab hle he hJ hm hd).trans ?_
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Icc
      (fun y hy => h₀ y hy)]
    simp

end Propagation

end NullPenrose.Characteristic.Quasilinear
