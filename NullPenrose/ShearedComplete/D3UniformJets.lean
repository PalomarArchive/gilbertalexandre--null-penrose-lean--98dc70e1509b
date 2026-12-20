module

public import NullPenrose.ShearedComplete.D3SmoothIntegral

/-!
# Parameter derivatives bounded uniformly along an entire generator

Uniform bounds belong to the parameter jets.  The generator variable is only
an index, so the estimates also apply to successive changes of variables
approaching an endpoint of the parameter range.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN

open Filter Topology MeasureTheory Set
open scoped ContDiff

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Each order has a uniform bound on the chosen set of parameters. -/
def UniformJets (f : ℝ → X → Y) (K : Set X) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ t, 0 < t → ∀ x ∈ K, ‖iteratedFDeriv ℝ n (f t) x‖ ≤ C

namespace UniformJets

variable {K : Set X} {L : Set Y} {f : ℝ → X → Y}

theorem mono (hf : UniformJets f K) {J : Set X} (hj : J ⊆ K) : UniformJets f J := by
  intro n
  obtain ⟨C,hC⟩ := hf n
  exact ⟨C,fun t ht x hx => hC t ht x (hj hx)⟩

theorem static {g : X → Y} (hK : IsCompact K) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) :
    UniformJets (fun _ => g) K := by
  intro n
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ n g) fun x hx =>
      ((hg x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  exact ⟨C,fun _ _ => hC⟩

theorem derivative (hf : UniformJets f K) :
    UniformJets (fun t => fderiv ℝ (f t)) K := by
  intro n
  obtain ⟨C,hC⟩ := hf (n+1)
  exact ⟨C,fun t ht x hx => norm_iteratedFDeriv_fderiv.trans_le (hC t ht x hx)⟩

theorem of_derivative (zero : ∃ C : ℝ, ∀ t, 0 < t → ∀ x ∈ K, ‖f t x‖ ≤ C)
    (hder : UniformJets (fun t => fderiv ℝ (f t)) K) : UniformJets f K := by
  rintro (_ | n)
  · simpa only [norm_iteratedFDeriv_zero] using zero
  obtain ⟨C,hC⟩ := hder n
  exact ⟨C,fun t ht x hx => norm_iteratedFDeriv_fderiv.symm.trans_le (hC t ht x hx)⟩

theorem prodMk {g : ℝ → X → Z} (hf : UniformJets f K) (hg : UniformJets g K)
    (hs : ∀ t, 0 < t → ∀ x ∈ K, ContDiffAt ℝ ∞ (f t) x)
    (ht : ∀ t, 0 < t → ∀ x ∈ K, ContDiffAt ℝ ∞ (g t) x) :
    UniformJets (fun t x => (f t x,g t x)) K := by
  intro n
  obtain ⟨C,hC⟩ := hf n
  obtain ⟨D,hD⟩ := hg n
  refine ⟨max C D,fun t h x hx => ?_⟩
  rw [iteratedFDeriv_prodMk (hs t h x hx) (ht t h x hx) (by simp),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hC t h x hx) (hD t h x hx)

/-- A common constant for any finite set of orders. -/
theorem bound (hf : UniformJets f K) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ n, ∀ t, 0 < t → ∀ x ∈ K, ‖iteratedFDeriv ℝ i (f t) x‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C,hC⟩ := hf 0
    refine ⟨max C 1,le_max_right _ _,fun i hi t ht x hx => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]
    exact (hC t ht x hx).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨C,hc,hC⟩ := ih
    obtain ⟨D,hD⟩ := hf (n+1)
    refine ⟨max C D,hc.trans (le_max_left _ _),fun i hi t ht x hx => ?_⟩
    rcases hi.eq_or_lt with rfl|hi
    · exact (hD t ht x hx).trans (le_max_right _ _)
    exact (hC i (Nat.lt_succ_iff.mp hi) t ht x hx).trans (le_max_left _ _)

/-- Pointwise form of the composition estimate.  The compact set used to
bound a family need not itself be a set of unique differentiability. -/
theorem norm_comp_le {f : X → Y} {g : Y → Z} {x : X} {n : ℕ} {C D : ℝ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨V,hV,hgV⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨U,hU,hfU⟩ := hf.contDiffOn le_rfl (by simp)
  let S := interior (U ∩ f ⁻¹' interior V)
  have hx : x ∈ S := mem_interior_iff_mem_nhds.mpr
    (inter_mem hU (hf.continuousAt (interior_mem_nhds.mpr hV)))
  have hS : IsOpen S := isOpen_interior
  have hSU : S ⊆ U := interior_subset.trans inter_subset_left
  have hm : MapsTo f S (interior V) := fun _ hy => (interior_subset hy).2
  rw [← iteratedFDerivWithin_of_isOpen n hS hx]
  refine norm_iteratedFDerivWithin_comp_le (hgV.mono interior_subset) (hfU.mono hSU)
    le_rfl isOpen_interior.uniqueDiffOn hS.uniqueDiffOn hm hx ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_interior (hm hx)]
    exact hC i hi
  intro i hi hn
  rw [iteratedFDerivWithin_of_isOpen i hS hx]
  exact hD i hi hn

theorem comp_family {g : ℝ → Y → Z} (hf : UniformJets f K)
    (hs : ∀ t, 0 < t → ∀ x ∈ K, ContDiffAt ℝ ∞ (f t) x)
    (hL : UniformJets g L) (hm : ∀ t, 0 < t → MapsTo (f t) K L)
    (hg : ∀ t, 0 < t → ∀ y ∈ L, ContDiffAt ℝ ∞ (g t) y) :
    UniformJets (fun t x => g t (f t x)) K := by
  intro n
  obtain ⟨C,_,hC⟩ := hL.bound n
  obtain ⟨D,hd,hD⟩ := hf.bound n
  refine ⟨n.factorial * C * D ^ n,fun t ht x hx => ?_⟩
  exact norm_comp_le ((hs t ht x hx).of_le (by simp))
    ((hg t ht _ (hm t ht hx)).of_le (by simp))
    (fun i hi => hC i hi t ht _ (hm t ht hx)) fun i hi hn =>
      (hD i hn t ht x hx).trans (le_self_pow₀ hd (Nat.ne_of_gt hi))

theorem comp {g : Y → Z} (hf : UniformJets f K)
    (hs : ∀ t, 0 < t → ∀ x ∈ K, ContDiffAt ℝ ∞ (f t) x)
    (hL : IsCompact L) (hm : ∀ t, 0 < t → MapsTo (f t) K L)
    (hg : ∀ y ∈ L, ContDiffAt ℝ ∞ g y) :
    UniformJets (fun t x => g (f t x)) K :=
  hf.comp_family hs (static hL hg) hm (fun _ _ => hg)

/-- A globally smooth function can be applied without specifying the range
when the intermediate space is finite-dimensional. -/
theorem comp_smooth [FiniteDimensional ℝ Y] {g : Y → Z} (hf : UniformJets f K)
    (hs : ∀ t, 0 < t → ∀ x ∈ K, ContDiffAt ℝ ∞ (f t) x)
    (hg : ContDiff ℝ ∞ g) : UniformJets (fun t x => g (f t x)) K := by
  obtain ⟨C,hC⟩ := hf 0
  let _ := FiniteDimensional.proper ℝ Y
  refine hf.comp hs (isCompact_closedBall (0 : Y) C) ?_ (fun _ _ => hg.contDiffAt)
  exact fun t ht x hx => by
    simpa only [Metric.mem_closedBall,dist_zero_right,norm_iteratedFDeriv_zero] using hC t ht x hx

/-- Restoring an integrable scalar weight gives all majorants needed for
differentiation under the generator integral. -/
theorem dominated {w : ℝ → ℝ} (hf : UniformJets f K)
    (hs : ∀ t, 0 < t → ∀ x ∈ K, ContDiffAt ℝ ∞ (f t) x)
    (hw : IntegrableOn w (Ioi 0)) (n : ℕ) :
    ∃ W : ℝ → ℝ, IntegrableOn W (Ioi 0) ∧
      ∀ x ∈ K, ∀ t, 0 < t → ‖iteratedFDeriv ℝ n (fun y => w t • f t y) x‖ ≤ W t := by
  obtain ⟨C,hC⟩ := hf n
  refine ⟨fun t => ‖w t‖ * C,hw.norm.mul_const _,fun x hx t ht => ?_⟩
  change ‖iteratedFDeriv ℝ n (w t • f t) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((hs t ht x hx).of_le (by simp)),norm_smul]
  exact mul_le_mul_of_nonneg_left (hC t ht x hx) (norm_nonneg _)

theorem smooth_weighted [CompleteSpace Y] {w : ℝ → ℝ} {p : X} (hf : UniformJets f K)
    (hk : K ∈ 𝓝 p) (hs : ∀ x ∈ K, ∀ t, 0 < t → ContDiffAt ℝ ∞ f.uncurry (t,x))
    (hw : IntegrableOn w (Ioi 0)) (hd : ∀ t, 0 < t → ContDiffAt ℝ ∞ w t) :
    ContDiffAt ℝ ∞ (fun q => ∫ t in Ioi (0:ℝ), w t • f t q) p := by
  apply Tail.smooth_all (f := fun q t => w t • f t q) hk
  · intro x hx t ht
    exact ((hd t ht).comp (x,t) contDiffAt_snd).smul
      ((hs x hx t ht).comp (g := f.uncurry) (x,t) (contDiffAt_snd.prodMk contDiffAt_fst))
  exact hf.dominated (fun t ht x hx =>
    (hs x hx t ht).comp x (contDiffAt_const.prodMk contDiffAt_id)) hw

end UniformJets

end NullPenrose.ShearedFit.RN
