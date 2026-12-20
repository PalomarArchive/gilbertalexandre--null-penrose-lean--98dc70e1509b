module

public import NullPenrose.Characteristic.QuasilinearCrossMatching
public import NullPenrose.Characteristic.QuasilinearWaveTransfer

/-!
# A smooth two-sided solution across a finite characteristic leg
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Reduction Chart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Formula F} {f g : Slice → F} {K Ω : Set Plane}
  {a b V : ℝ} {q : Slice} {z : ℝ × Plane}

open NullPenrose.Characteristic.Quasilinear

def collar (a b V : ℝ) (Ω : Set Plane) : Set Slice :=
  Ioo a b ×ˢ (Ioo 0 V ×ˢ Ω)

theorem collar_open (hΩ : IsOpen Ω) : IsOpen (collar a b V Ω) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod hΩ)

theorem op_of_jets (P : Formula F) (hf : ContDiffAt ℝ ∞ f q) (hg : ContDiffAt ℝ ∞ g q)
    (he : ∀ n, iteratedFDeriv ℝ n f q = iteratedFDeriv ℝ n g q) :
    f q = g q ∧ P.op f q = P.op g q := by
  have h₀ : f q = g q := by
    rw [← iteratedFDeriv_zero_apply (𝕜 := ℝ) (m := fun _ => 0) (f := f) (x := q),
      he,iteratedFDeriv_zero_apply]
  have h₁ : first f q = first g q := by
    funext i
    have ht := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := f) (x := q) (fun _ => axis i)
    rw [he,iteratedFDeriv_one_apply] at ht
    exact ht.symm
  have h₂ : second f q = second g q := by
    funext i j
    rw [← Wave.slice_second hf,← Wave.slice_second hg]
    have ht := iteratedFDeriv_two_apply (𝕜 := ℝ) f q ![axis i,axis j]
    rw [he,iteratedFDeriv_two_apply] at ht
    exact ht.symm
  exact ⟨h₀,by rw [Formula.op,Formula.op,h₀,h₁,h₂]⟩

variable [FiniteDimensional ℝ F]

theorem Matching.flat (h : Matching P f g a b V Ω) :
    Flat (g-f) {q | q ∈ collar a b V Ω ∧ q.1 = 0} := by
  apply flat_of_jets h.left_smooth h.right_smooth (collar_open h.open_angles)
  intro k y hy
  exact h.transverse_jets k _ hy.2.2 _ (Ioo_subset_Icc_self hy.2.1)

theorem Matching.full_leg_jets (h : Matching P f g a b V Ω) (hq : q ∈ longLeg V Ω)
    (k : ℕ) : iteratedFDeriv ℝ k f q = iteratedFDeriv ℝ k g q := by
  rcases q with ⟨s,t,x⟩
  have hs : s = 0 := hq.1
  subst s
  let L (t : ℝ) : Slice := (0,t,x)
  have hc : Continuous (fun t => iteratedFDeriv ℝ k (g-f) (L t)) :=
    ((show ContDiff ℝ ∞ (g-f) from h.right_smooth.sub h.left_smooth).continuous_iteratedFDeriv
      (by simp)).comp (by unfold L; fun_prop)
  have he : Icc 0 V ⊆ {t | iteratedFDeriv ℝ k (g-f) (L t) = 0} := by
    rw [← closure_Ioo h.time.ne]
    refine closure_minimal ?_ (isClosed_eq hc continuous_const)
    exact fun s hs => h.flat k _ ⟨⟨⟨h.negative,h.positive⟩,hs,hq.2.2⟩,rfl⟩
  have hz : iteratedFDeriv ℝ k (g-f) (0,t,x) = 0 := he hq.2.1
  rw [iteratedFDeriv_sub_apply (h.right_smooth.contDiffAt.of_le (by simp))
    (h.left_smooth.contDiffAt.of_le (by simp))] at hz
  exact (sub_eq_zero.mp hz).symm

theorem Matching.pasted_jets (h : Matching P f g a b V Ω) (hq : q ∈ collar a b V Ω) :
    ContDiffAt ℝ ∞ (join f g) q ∧
      (q.1 ≤ 0 → ∀ k, iteratedFDeriv ℝ k (join f g) q = iteratedFDeriv ℝ k f q) ∧
      (0 ≤ q.1 → ∀ k, iteratedFDeriv ℝ k (join f g) q = iteratedFDeriv ℝ k g q) :=
  join_jets h.left_smooth h.right_smooth (collar_open h.open_angles) hq h.flat

/-- The two one-sided solutions paste into one smooth solution on an
open neighborhood, with all derivatives inherited from the corresponding
side even at the joining hypersurface. -/
theorem smooth_join (h : Matching P f g a b V Ω) :
    Wave.LocalSolution P (collar a b V Ω) (join f g) := by
  have hs (q) (hq : q ∈ collar a b V Ω) :
      (q,join f g q) ∈ P.domain ∧ P.op (join f g) q = 0 := by
    obtain ⟨hd,hl,hr⟩ := h.pasted_jets hq
    have hv := Ioo_subset_Icc_self hq.2.1
    rcases le_total q.1 0 with hs | hs
    · obtain ⟨h₁,h₂⟩ := op_of_jets P hd h.left_smooth.contDiffAt (hl hs)
      rw [h₁,h₂]
      exact h.left q ⟨⟨hq.1.1.le,hs⟩,hv,hq.2.2⟩
    obtain ⟨h₁,h₂⟩ := op_of_jets P hd h.right_smooth.contDiffAt (hr hs)
    rw [h₁,h₂]
    exact h.right q ⟨⟨hs,hq.1.2.le⟩,hv,hq.2.2⟩
  exact ⟨fun q hq => (h.pasted_jets hq).1,fun q hq => (hs q hq).1,
    fun q hq => (hs q hq).2⟩

theorem smooth_join_on (h : Matching P f g a b V Ω) :
    ContDiffOn ℝ ∞ (join f g) (collar a b V Ω) :=
  fun p hp => ((smooth_join h).smooth p hp).contDiffWithinAt

end NullPenrose.Characteristic.Goursat.Crossing
