module

public import NullPenrose.Restart.CornerConstraint
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Periodic localization of wave coefficients on a large spatial torus
-/

@[expose] public section

namespace NullPenrose.Characteristic.Quasilinear.Wave

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Lattice

def shift (p : Point) : Axis → ℤ := fun i => -round (p.2 i)

def center (p : Point) := translate p (shift p)

theorem centered (p : Point) : ‖(center p).2‖ ≤ 1/2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  intro i
  simpa [center,translate,shift,sub_eq_add_neg] using abs_sub_round (p.2 i)

theorem center_translate (p : Point) (z : Axis → ℤ) :
    center (translate p z) = center p := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  simp [center,translate,shift,round_add_intCast]

theorem separates (p : Point) {m n : Axis → ℤ} (h : m ≠ n) :
    1 ≤ ‖(translate p m).2‖ + ‖(translate p n).2‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have h₀ : (1:ℝ) ≤ |((m i - n i : ℤ) : ℝ)| :=
    by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  have he : ((m i - n i : ℤ) : ℝ) =
      (translate p m).2 i - (translate p n).2 i := by
    simp [translate]
  rw [he, ← Real.norm_eq_abs] at h₀
  exact h₀.trans ((norm_sub_le _ _).trans
    (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)))

/-- Independence of spatial position outside the inner box. Time and
parameter dependence are retained on the exterior. -/
def Localized {G : Type} (f : Point → G) : Prop :=
  ∀ p q, p.1 = q.1 → 1/3 ≤ ‖p.2‖ → 1/3 ≤ ‖q.2‖ → f p = f q

theorem near_cell {G : Type} {f : Point → G} (hf : Localized f)
    {p : Point} {n : Axis → ℤ} (h : ‖(translate p n).2‖ < 2/3) :
    f (center p) = f (translate p n) := by
  by_cases he : shift p = n
  · rw [center,he]
  have hm := separates p he
  change 1 ≤ ‖(center p).2‖ + ‖(translate p n).2‖ at hm
  exact hf _ _ rfl (by linarith) (by linarith [centered p])

theorem inside {G : Type} {f : Point → G} (hf : Localized f)
    {p : Point} (h : ‖p.2‖ < 2/3) : f (center p) = f p := by
  have he : translate p 0 = p := by ext <;> simp [translate]
  exact (near_cell hf (n := 0) (p := p) (by rwa [he])).trans (congrArg f he)

theorem local_shift {G : Type} {f : Point → G} (hf : Localized f) (p : Point) :
    (fun q => f (center q)) =ᶠ[𝓝 p] fun q => f (q + periodVector (shift p)) := by
  have h : Continuous (fun q : Point => ‖(q + periodVector (shift p)).2‖) := by fun_prop
  have he : ‖(p + periodVector (shift p)).2‖ < 2/3 := by
    rw [← translate_eq]
    exact (centered p).trans_lt (by norm_num)
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds he)] with q hq
  rw [← translate_eq]
  exact near_cell hf (by rwa [translate_eq])

variable {f : Point → F}

theorem smooth (hf : Localized f) (hs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q => f (center q)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have h : ContDiff ℝ ∞ (fun q => f (q + periodVector (shift p))) := by fun_prop
  exact h.contDiffAt.congr_of_eventuallyEq (local_shift hf p)

theorem jets (hf : Localized f) (p : Point) (k : ℕ) :
    iteratedFDeriv ℝ k (fun q => f (center q)) p =
      iteratedFDeriv ℝ k f (center p) := by
  rw [((local_shift hf p).iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_comp_add_right,center,translate_eq]

theorem small (hf : Localized f) {k : ℕ} {a b ε : ℝ} (hs : Small k f a b ε) :
    Small k (fun q => f (center q)) a b ε := by
  intro n hn p hp
  rw [jets hf]
  exact hs n hn _ hp

theorem periodic {g : Point × E → F}
    (h : Localized (fun p y => g (p,y))) (hg : ContDiff ℝ ∞ g) :
    PeriodicField (fun z : Point × E => g (center z.1,z.2)) := by
  refine ⟨?_, fun p z y => by rw [center_translate]⟩
  rw [contDiff_iff_contDiffAt]
  intro p
  have hs : ContDiff ℝ ∞ (fun z : Point × E =>
      g (z.1 + periodVector (shift p.1), z.2)) := by fun_prop
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto p).eventually (local_shift h p.1)] with z hz
  exact congrFun hz z.2

def cutoff : ContDiffBump (0:Space) where
  rIn := 1/4
  rOut := 1/3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem cutoff_zero {x : Space} (h : 1/3 ≤ ‖x‖) : cutoff x = 0 :=
  cutoff.zero_of_le_dist (by rw [dist_zero_right]; exact h)

theorem cutoff_one {x : Space} (h : ‖x‖ ≤ 1/4) : cutoff x = 1 :=
  cutoff.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact h)

def blend (d : F) (g : Point × E → F) (z : Point × E) :=
  cutoff z.1.2 • g z + (1 - cutoff z.1.2) • d

def wrap (d : F) (g : Point × E → F) (z : Point × E) :=
  blend d g (center z.1,z.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem localized_blend (d : F) (g : Point × E → F) :
    Localized (fun p y => blend d g (p,y)) := by
  intro p q _ hp hq
  funext y
  simp [blend,cutoff_zero hp,cutoff_zero hq]

theorem periodic_wrap (d : F) {g : Point × E → F} (hg : ContDiff ℝ ∞ g) :
    PeriodicField (wrap d g) := by
  have h : ContDiff ℝ ∞ (fun z : Point × E => cutoff z.1.2) :=
    cutoff.contDiff.comp contDiff_fst.snd
  exact periodic (localized_blend d g) ((h.fun_smul hg).add
    ((contDiff_const.sub h).fun_smul contDiff_const))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem wrap_inside (d : F) (g : Point × E → F) {p : Point} (h : ‖p.2‖ ≤ 1/4) (y : E) :
    wrap d g (p,y) = g (p,y) := by
  have he := inside (localized_blend d g) (p := p) (h.trans_lt (by norm_num))
  exact (congrFun he y).trans (by simp [blend,cutoff_one h])

def baseline (L : ℝ) : Coeff := fun i j => if i = j then (L^2)⁻¹ else 0

theorem baseline_symmetric (L : ℝ) : Symmetric (baseline L) := by
  intro i j
  simp [baseline, eq_comm]

theorem baseline_positive {L : ℝ} (hL : 0 < L) : Positive (baseline L) := by
  intro w hw
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have he : w i ≠ 0 := hi
  simp only [baseline,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [mul_assoc]
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (by positivity) (mul_self_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (by positivity) (mul_self_pos.mpr he)⟩

theorem convex_positive {A B : Coeff} (ha : Positive A) (hb : Positive B)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) : Positive (s • A + (1-s) • B) := by
  intro w hw
  have he := ha w hw
  have hf := hb w hw
  simp only [Pi.add_apply,Pi.smul_apply, smul_eq_mul,add_mul,Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  simp only [mul_assoc] at he hf
  by_cases hz : s = 0
  · simpa [hz] using hf
  exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs (Ne.symm hz)) he)
    (mul_nonneg (sub_nonneg.mpr ht) hf.le)

end Lattice

end

end NullPenrose.Characteristic.Quasilinear.Wave
