module

public import NullPenrose.Uniformization.GlobalPole

/-!
# The compactified angular map

A proper planar coordinate with a holomorphic end and nonzero
linear coefficient extends smoothly across the pole. The extension
is an actual ambient map defined on all of ℝ³.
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



open Bornology Complex
open CK.Chart (point point_unit)

def compactify (g : ℂ → ℂ) := fill (pt north) (point ∘ g)

lemma compactify_point (g : ℂ → ℂ) (z : ℂ) :
    compactify g (point z) = point (g z) := fill_point _ _ _

lemma compactify_north (g : ℂ → ℂ) : compactify g (pt north) = pt north := fill_north _ _

lemma compactify_unit (g : ℂ → ℂ) (x : V3) (hx : x ⬝ᵥ x = 1) :
    compactify g x ⬝ᵥ compactify g x = 1 := by
  by_cases hn : x = pt north
  · rw [hn,compactify_north,pt_dot_self]
  rw [← point_label hx ((away_iff hx).mpr hn),compactify_point,point_unit]

lemma compactify_comp {f g : ℂ → ℂ} (he : LeftInverse g f) (x : V3) (hx : x ⬝ᵥ x = 1) :
    compactify g (compactify f x) = x := by
  by_cases hn : x = pt north
  · rw [hn,compactify_north,compactify_north]
  rw [← point_label hx ((away_iff hx).mpr hn),compactify_point,compactify_point,he]


lemma compactify_bij (g : ℂ ≃ₜ ℂ) : BijOn (compactify g) S2 S2 := by
  have hl := compactify_comp (show LeftInverse g.symm g from g.symm_apply_apply)
  have hr := compactify_comp (show LeftInverse g g.symm from g.apply_symm_apply)
  refine ⟨fun x hx => compactify_unit g x hx,fun x hx y hy he => ?_,fun y hy => ?_⟩
  · rw [← hl x hx,← hl y hy,he]
  exact ⟨_,compactify_unit g.symm y hy,hr _ hy⟩

lemma at_pole {g : ℂ → ℂ} (h : Tendsto g (cobounded ℂ) (cobounded ℂ)) :
    compactify g ∘ other =ᶠ[𝓝 (0:ℂ)] other ∘ reciprocal g := by
  have he := (h.comp tendsto_inv₀_nhdsNE_zero).eventually not_zero
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with w hw
  by_cases hz : w = 0
  · simp [hz,other_zero,compactify_north]
  have hn : g w⁻¹ ≠ 0 := hw hz
  have hp : other w = point w⁻¹ := by simpa using other_inv (inv_ne_zero hz)
  rw [comp_apply,comp_apply,reciprocal_at hz,other_inv hn,hp,compactify_point]

lemma smooth_radial {k : ℕ} {g : ℂ → ℂ} (hg : ContDiff ℝ k g)
    (h : Tendsto g (cobounded ℂ) (cobounded ℂ))
    (hp : ContDiffAt ℝ k (reciprocal g) 0)
    (x : V3) (hx : x ⬝ᵥ x ≠ 0) :
    ContDiffAt ℝ k (fun y => compactify g (pt (radialSph y))) x := by
  have hd : ContDiffAt ℝ k nrm x := contDiffAt_nrm hx
  have hn : ∀ᶠ y in 𝓝 x, y ⬝ᵥ y ≠ 0 :=
    (contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_ne hx
  by_cases ha : nrm x = pt north
  · have hs : ContDiffAt ℝ k northLabel (nrm x) := by
      rw [ha]
      exact northLabel_smooth.of_le (by simp)
    have hi := hs.comp x hd
    have he : (northLabel ∘ nrm) x = 0 := by rw [comp_apply,ha,northLabel_north]
    rw [← he] at hp
    refine ((other_smooth.of_le (by simp)).contDiffAt.comp x
      (hp.comp x hi)).congr_of_eventuallyEq ?_
    have hc : ∀ᶠ y in 𝓝 x, away (flip (nrm y)) := by
      exact (flip_smooth.continuous.continuousAt.comp hd.continuousAt).eventually
        (away_open.mem_nhds (by rw [comp_apply,ha]; exact north_away))
    have ht := hi.continuousAt.tendsto
    rw [he] at ht
    filter_upwards [hn,hc,ht.eventually (at_pole h)] with y hy hc' hw
    rw [pt_radialSph hy]
    change compactify g _ = other (reciprocal g (northLabel (nrm y)))
    rw [← show compactify g (other (northLabel (nrm y))) =
      other (reciprocal g (northLabel (nrm y))) from hw, other_northLabel (nrm_dot_self hy) hc']
  have ha' := (away_iff (nrm_dot_self hx)).mpr ha
  have hs := (label_smooth ha').of_le (show (k:WithTop ℕ∞) ≤ ∞ by simp)
  refine (((point_smooth.of_le (by simp)).comp hg).contDiffAt.comp x
    (hs.comp x hd)).congr_of_eventuallyEq ?_
  filter_upwards [hn,hd.continuousAt.eventually (away_open.mem_nhds ha')] with y hy hy'
  rw [pt_radialSph hy,compactify,fill_away (nrm_dot_self hy) hy']
  rfl

theorem compactify_smooth {k : ℕ} {g : ℂ → ℂ} (hg : ContDiff ℝ k g)
    (h : Tendsto g (cobounded ℂ) (cobounded ℂ))
    (hp : ContDiffAt ℝ k (reciprocal g) 0) : ContDiff ℝ k (compactify g) := by
  unfold compactify fill
  apply ambient_smooth
  intro x hx
  have hs := smooth_radial hg h hp x hx
  simp only [compactify,fill,ambient_pt] at hs
  exact hs

namespace Coordinate

variable {m k : ℕ} {D : Plane m} (P : Coordinate D k)

def relabel (hk : 1 ≤ k) : V3 → V3 := compactify (P.homeomorph hk).symm

theorem relabel_smooth (hk : 1 ≤ k) : ContDiff ℝ k (P.relabel hk) :=
  compactify_smooth (P.inverse_smooth hk) (P.inverse_far hk)
    ((reciprocal_analytic (P.inverse_asymptotic hk) (inv_ne_zero P.regular)
      (P.inverse_holomorphic hk)).contDiffAt.restrict_scalars ℝ)

lemma relabel_bij (hk : 1 ≤ k) : BijOn (P.relabel hk) S2 S2 :=
  compactify_bij (P.homeomorph hk).symm

end Coordinate

end

end NullPenrose.Uniformization.Global
