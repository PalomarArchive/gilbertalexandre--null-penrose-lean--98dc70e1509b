module

public import NullPenrose.Restart.CornerHyperbolic

/-!
# The auxiliary variables are the derivatives of a genuine wave solution
-/

@[expose] public section

namespace NullPenrose.Characteristic.Quasilinear.Wave

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def primary (Y : Point → Bundle F) (p : Point) := (Y p).1

def temporal (Y : Point → Bundle F) (p : Point) := (Y p).2.1

def gradient (Y : Point → Bundle F) (j : Axis) (p : Point) := (Y p).2.2 j

variable {V : Type}
    {Y : Point → Bundle F} {p : Point}

theorem primary_smooth (h : ContDiffAt ℝ ∞ Y p) : ContDiffAt ℝ ∞ (primary Y) p :=
  h.fst

theorem temporal_deriv (h : ContDiffAt ℝ ∞ Y p) (v : Point) :
    along v (temporal Y) p = (along v Y p).2.1 :=
  along_linear (h.differentiableAt (by simp)) speed v

theorem gradient_deriv (h : ContDiffAt ℝ ∞ Y p) (j : Axis) (v : Point) :
    along v (gradient Y j) p = (along v Y p).2.2 j :=
  along_linear (h.differentiableAt (by simp)) (spatial j) v

namespace Equation

variable {Q : Equation F V} {v : Point → V} {a b δ : ℝ}
    (h : Solution Q.matrix Q.source v a b δ Y)

include h

theorem reduction (hp : p ∈ region a b) :
    along time (primary Y) p = temporal Y p ∧
    ∀ j, along time (gradient Y j) p = along (step j) (temporal Y) p := by
  have he := Q.entries p (Y p) (along time Y p) (fun i => along (step i) Y p) (v p)
    (h.equation p hp)
  have hs := h.smooth p hp
  exact ⟨(along_linear (hs.differentiableAt (by simp)) value time).trans he.1, fun j =>
    ((gradient_deriv hs j time).trans (he.2.2 j)).trans (temporal_deriv hs (step j)).symm⟩

theorem mixed (hp : p ∈ region a b) (j : Axis) :
    along time (gradient Y j) p = along time (along (step j) (primary Y)) p := by
  have he : temporal Y =ᶠ[𝓝 p] along time (primary Y) :=
    ((region_open a b).eventually_mem hp).mono fun _ hx => (reduction h hx).1.symm
  rw [(reduction h hp).2, along_congr he, along_comm (primary_smooth (h.smooth p hp))]

/-- Integrability constraints of the auxiliary gradient system. The source
is supported to the future of the initial slice, so a nonempty open band
of zero initial data is available. -/
theorem firstJet_eq {c : ℝ} (hc : c ∈ Ioo a b)
    (hz : ∀ q ∈ region a c, Y q = 0) (hp : p ∈ region a b) :
    firstJet (primary Y) p = Y p := by
  refine Prod.ext rfl (Prod.ext (reduction h hp).1 (funext fun i => ?_))
  let H := fun q => gradient Y i q - along (step i) (primary Y) q
  have hg (q) (hq : q ∈ region a b) : ContDiffAt ℝ ∞ (gradient Y i) q :=
    ((spatial (F := F) i).contDiff.contDiffAt).comp q (h.smooth q hq)
  have hk (q) (hq : q ∈ region a b) : ContDiffAt ℝ ∞ (along (step i) (primary Y)) q :=
    along_smooth (primary_smooth (h.smooth q hq)) _
  have hs (q) (hq : q ∈ region a b) : ContDiffAt ℝ ∞ H q :=
    (hg q hq).sub (hk q hq)
  have hd (q) (hq : q ∈ region a b) : along time H q = 0 := by
    have h₁ := (hg q hq).differentiableAt (by simp)
    have h₂ := (hk q hq).differentiableAt (by simp)
    change along time (gradient Y i - along (step i) (primary Y)) q = _
    rw [along, fderiv_sub h₁ h₂, sub_apply]
    exact sub_eq_zero.mpr (mixed h hq i)
  obtain ⟨t,ht,hc'⟩ := exists_between hc.1
  have hm : (t,p.2) ∈ region a c := ⟨⟨ht,hc'⟩,mem_univ _⟩
  have he : primary Y =ᶠ[𝓝 (t,p.2)] fun _ => 0 :=
    ((region_open a c).eventually_mem hm).mono fun q hq => congrArg Prod.fst (hz q hq)
  have hi : H (t,p.2) = 0 := by
    unfold H gradient
    rw [hz _ hm, along_congr he, along]
    simp
  exact (sub_eq_zero.mp ((time_constant hs hd hp.1 ⟨ht,hc'.trans hc.2⟩ p.2).trans hi)).symm

omit h

def Satisfies (Q : Equation F V) (v : Point → V) (a b : ℝ) (u : Point → F) : Prop :=
  ∀ p ∈ region a b, along time (along time u) p =
    (∑ i, (Q.B (p,u p) i • along (step i) (along time u) p +
      ∑ j, Q.C (p,u p) i j • along (step i) (along (step j) u) p)) +
      Q.R (p,firstJet u p,v p)

include h

theorem wave_eq {c : ℝ} (hc : c ∈ Ioo a b) (hz : ∀ q ∈ region a c, Y q = 0) :
    Q.Satisfies v a b (primary Y) := by
  intro p hp
  have ht : along time (primary Y) =ᶠ[𝓝 p] temporal Y :=
    ((region_open a b).eventually_mem hp).mono fun _ hx => (reduction h hx).1
  have hs (i : Axis) : along (step i) (primary Y) =ᶠ[𝓝 p] gradient Y i :=
    ((region_open a b).eventually_mem hp).mono fun q hq =>
      congrArg (fun y : Bundle F => y.2.2 i) (firstJet_eq h hc hz hq)
  have he := Q.entries p (Y p) (along time Y p) (fun i => along (step i) Y p) (v p)
    (h.equation p hp)
  simp only [firstJet_eq h hc hz hp, along_congr ht, along_congr (hs _),
    temporal_deriv (h.smooth p hp), gradient_deriv (h.smooth p hp)]
  exact he.2.1

omit h

/-- The perturbation and all of its first derivatives are small on the
interior of the closed Cauchy time interval. -/
structure Solves (Q : Equation F V) (v : Point → V)
    (a b c δ : ℝ) (u : Point → F) : Prop where
  smooth : ∀ p ∈ region a b, ContDiffAt ℝ ∞ u p
  initial : ∀ p ∈ region a c, u p = 0
  periodic : ∀ p z, u (translate p z) = u p
  small : ∀ p ∈ region a b, ‖firstJet u p‖ ≤ δ
  satisfies : Q.Satisfies v a b u

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem solve (hs : Stable Q.matrix Q.source a b) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : Point → V, ContDiff ℝ ∞ v →
      (∀ p z, v (translate p z) = v p) → Small 8 v a b ε →
      ∀ c ∈ Ioo a b, (∀ p : Point, p.1 ∈ Icc a c → v p = 0) →
        ∃ u, Q.Solves v a b c δ u := by
  obtain ⟨ε,hε,h⟩ := hs δ hδ
  refine ⟨ε,hε,?_⟩
  intro z hz hp he c hc h₀
  obtain ⟨U,hU,hV⟩ := h z hz hp he
  have hi : ∀ p ∈ region a c, U p = 0 := by
    intro p hq
    exact hV p.1 ⟨hq.1.1.le, (hq.1.2.trans hc.2).le⟩
      (fun q hq' => h₀ q ⟨hq'.1, hq'.2.trans hq.1.2.le⟩) p.2
  refine ⟨primary U, fun p hq => primary_smooth (hU.smooth p hq),
    fun p hq => congrArg Prod.fst (hi p hq), fun p w => congrArg Prod.fst (hU.periodic p w),
    ?_,wave_eq hU hc hi⟩
  intro p hq
  rw [firstJet_eq hU hc hi hq]
  exact hU.value p ⟨⟨hq.1.1.le,hq.1.2.le⟩,hq.2⟩

end Equation

end

end NullPenrose.Characteristic.Quasilinear.Wave
