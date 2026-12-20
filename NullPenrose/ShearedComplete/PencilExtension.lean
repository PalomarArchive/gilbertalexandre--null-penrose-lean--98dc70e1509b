module

public import NullPenrose.ShearedComplete.PolarPencil

/-!
# Attaching the optical continuation

A terminally normalized parallel coframe automatically joins the appended
round coframe in the conformal slot with equal first derivatives. The
anticonformal first derivative keeps its one-sided value at the join.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)

lemma join_deriv {T : ℝ} {f g : ℝ → ℂ} {d : ℂ} (hf : HasDerivAt f d T)
    (hg : HasDerivAt g d T) (he : f T = g T) :
    HasDerivAt (fun s => if s ≤ T then f s else g s) d T := by
  let h (s : ℝ) := if s ≤ T then f s else g s
  have hl : HasDerivWithinAt h d (Iic T) T :=
    hf.hasDerivWithinAt.congr_of_mem (fun _ hs => ite_eq_left hs) le_rfl
  have hr : HasDerivWithinAt h d (Ici T) T := by
    refine hg.hasDerivWithinAt.congr_of_mem ?_ le_rfl
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact (ite_eq_left le_rfl).trans he
    · exact ite_eq_right hlt.not_ge
  have hu := hl.union hr
  rw [Iic_union_Ici] at hu
  exact hasDerivWithinAt_univ.mp hu

namespace Pencil

variable (X : Pencil)

def u : ℝ := X.R - X.T

def α (s : ℝ) : ℂ := if s ≤ X.T then plus (X.M s) else ((s + X.u : ℝ) : ℂ)

def β (s : ℝ) : ℂ := if s ≤ X.T then minus (X.M s) else 0

def α₁ (s : ℝ) : ℂ := plus (X.V (min s X.T))

def β₁ (s : ℝ) : ℂ := if s ≤ X.T then minus (X.V s) else 0

def j (s : ℝ) : ℝ := if s ∈ Icc 0 X.T then focusing (X.M s) (X.A s) else 0

lemma terminal : X.T + X.u = X.R := by rw [u, add_sub_cancel]

lemma pos : 0 < X.T + X.u := by rw [X.terminal]; exact X.size

variable {s : ℝ}

lemma conformal_inner (hs : s ≤ X.T) : X.α s = plus (X.M s) := ite_eq_left hs

lemma conformal_velocity (hs : s ≤ X.T) : X.α₁ s = plus (X.V s) := by
  rw [α₁,min_eq_left hs]

lemma shear_inner (hs : s ≤ X.T) : X.β s = minus (X.M s) := ite_eq_left hs

lemma shear_velocity (hs : s ≤ X.T) : X.β₁ s = minus (X.V s) := ite_eq_left hs

lemma density (hs : s ∈ Icc 0 X.T) : X.j s = focusing (X.M s) (X.A s) := ite_eq_left hs

lemma conformal_tail (hs : X.T ≤ s) : X.α s = ((s + X.u : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hs with rfl | h
  · rw [X.conformal_inner le_rfl,X.terminal_plus,X.terminal]
  · exact ite_eq_right h.not_ge

lemma shear_tail (hs : X.T ≤ s) : X.β s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | h
  · rw [X.shear_inner le_rfl,X.terminal_minus]
  · exact ite_eq_right h.not_ge

lemma affine_deriv (t : ℝ) :
    HasDerivAt (fun s => ((s + X.u : ℝ) : ℂ)) (1:ℂ) t := by
  simpa only [Complex.ofReal_one] using ((hasDerivAt_id' t).add_const X.u).ofReal_comp

lemma dα (s : ℝ) : HasDerivAt X.α (X.α₁ s) s := by
  rcases lt_trichotomy s X.T with hs | rfl | hs
  · rw [X.conformal_velocity hs.le]
    exact (deriv_plus (X.dM s)).congr_of_eventuallyEq
      (eventually_of_mem (gt_mem_nhds hs) (fun _ ht => X.conformal_inner ht.le))
  · rw [X.conformal_velocity le_rfl,X.terminal_slope]
    exact join_deriv ((deriv_plus (X.dM X.T)).congr_deriv X.terminal_slope)
      (X.affine_deriv X.T) (by rw [X.terminal,X.terminal_plus])
  · rw [α₁,min_eq_right hs.le,X.terminal_slope]
    exact (X.affine_deriv s).congr_of_eventuallyEq
      (eventually_of_mem (lt_mem_nhds hs) (fun _ ht => X.conformal_tail ht.le))

lemma det_pos (hs : 0 ≤ s) : Complex.normSq (X.β s) < Complex.normSq (X.α s) := by
  rcases le_or_gt s X.T with h | h
  · rw [X.shear_inner h, X.conformal_inner h, ← sub_pos, ← Matrix2x2.det_eq]
    exact X.orientation _ ⟨hs,h⟩
  · have hp : 0 < s + X.u := X.pos.trans (add_lt_add_left h X.u)
    rw [X.shear_tail h.le, X.conformal_tail h.le, map_zero, Complex.normSq_ofReal]
    exact mul_pos hp hp

/-- The optical data, now extended by the normalized round vacuum end. -/
def ray : ShearRay where
  T := X.T
  hT := X.time
  u := X.u
  hTu := X.pos
  α := X.α
  α₁ := X.α₁
  α₂ s := plus (X.A s)
  β := X.β
  β₁ := X.β₁
  β₂ s := minus (X.A s)
  j := X.j
  hα s _ := X.dα s
  hα₁c := ((cont_plus X.vc).comp (continuous_id.min continuous_const)).continuousOn
  hα₂ _ hs := (deriv_plus (X.dV _)).congr_of_eventuallyEq
    (eventually_of_mem (gt_mem_nhds hs.2) (fun _ ht => X.conformal_velocity ht.le))
  hβ _ hs := by
    rw [X.shear_velocity hs.2.le]
    exact (deriv_minus (X.dM _)).congr_of_eventuallyEq
      (eventually_of_mem (gt_mem_nhds hs.2) (fun _ ht => X.shear_inner ht.le))
  hβc := (cont_minus X.mc).continuousOn.congr fun _ hs => X.shear_inner hs.2
  hβ₁c := (cont_minus X.vc).continuousOn.congr fun _ hs => X.shear_velocity hs.2
  hβ₂ _ hs := (deriv_minus (X.dV _)).congr_of_eventuallyEq
    (eventually_of_mem (gt_mem_nhds hs.2) (fun _ ht => X.shear_velocity ht.le))
  hαtail _ := X.conformal_tail
  hβtail _ := X.shear_tail
  hβ₁tail _ ht := ite_eq_right ht.not_ge
  hdet _ := X.det_pos
  hcof _ hs := by
    rw [X.conformal_inner hs.2.le, X.shear_inner hs.2.le, X.conformal_velocity hs.2.le,
      X.shear_velocity hs.2.le]
    exact X.twist (Ioo_subset_Icc_self hs)
  htwist s hs := by
    have hc := Ioo_subset_Icc_self hs
    rw [X.conformal_inner hc.2, X.shear_inner hc.2, ← Matrix2x2.det_eq, X.density hc]
    apply Complex.ext
    · exact pairing_focus _ _ (X.orientation s hc)
    · exact X.twist_second hs
  hjc := X.focus_cont.congr fun _ hs => X.density hs
  hj0 s := by
    by_cases h : s ∈ Icc 0 X.T
    · rw [X.density h]
      exact X.nonneg s h
    · rw [j,ite_eq_right h]
  hjtail _ h := ite_eq_right (fun hs => h.not_ge hs.2)

lemma ray_M (hs : s ≤ X.T) : E X.ray s = X.M s := by
  change ofPM (X.α s) (X.β s) = _
  rw [X.conformal_inner hs,X.shear_inner hs,ofPM_decompose]

lemma ray_V (hs : s ≤ X.T) : E₁ X.ray s = X.V s := by
  change ofPM (X.α₁ s) (X.β₁ s) = _
  rw [X.conformal_velocity hs,X.shear_velocity hs,ofPM_decompose]

lemma ray_A (s : ℝ) : E₂ X.ray s = X.A s := ofPM_decompose _

lemma ray_det (hs : s ∈ Icc 0 X.T) : X.ray.r s ^ 2 = (X.M s).det := by
  rw [← X.ray_M hs.2, det_E, X.ray.r_sq hs.1]

end Pencil


end

end NullPenrose.ShearedFit
