module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Nearest-point projection onto a closed convex set

For a nonempty complete convex set `K` in a real inner product space, `convexProj K x` is the
unique point of `K` closest to `x` (the Hilbert projection theorem
`exists_norm_eq_iInf_of_complete_convex`). It lies in `K` (`convexProj_mem`), fixes `K`
(`convexProj_of_mem`), is characterized by the variational inequality
`⟪x - convexProj K x, w - convexProj K x⟫ ≤ 0` for `w ∈ K` (`convexProj_inner_le`), and is
`1`-Lipschitz (`lipschitzWith_convexProj`). It is used as a continuous retraction onto compact
convex sets in the proof of the Brouwer fixed-point theorem.
-/

@[expose] public section

namespace NullPenrose.Degree

noncomputable section

open Set Metric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open scoped Classical in
/-- The nearest-point projection onto `K`; the identity when `K` is not a nonempty complete
convex set. -/
def convexProj (K : Set F) (x : F) : F :=
  if h : K.Nonempty ∧ IsComplete K ∧ Convex ℝ K then
    Classical.choose (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1 h.2.2 x)
  else x

variable {K : Set F}

lemma convexProj_spec (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (x : F) :
    convexProj K x ∈ K ∧ ∀ w ∈ K, inner ℝ (x - convexProj K x) (w - convexProj K x) ≤ 0 := by
  have hs := Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hc hK x)
  have he : convexProj K x =
      Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hc hK x) := by
    simp only [convexProj, hne, hc, hK, and_self, ↓reduceDIte]
  rw [he]
  exact ⟨hs.1, (norm_eq_iInf_iff_real_inner_le_zero hK hs.1).1 hs.2⟩

lemma convexProj_mem (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (x : F) :
    convexProj K x ∈ K :=
  (convexProj_spec hne hc hK x).1

lemma convexProj_inner_le (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (x : F)
    {w : F} (hw : w ∈ K) : inner ℝ (x - convexProj K x) (w - convexProj K x) ≤ 0 :=
  (convexProj_spec hne hc hK x).2 w hw

lemma convexProj_of_mem (hc : IsComplete K) (hK : Convex ℝ K) {x : F} (hx : x ∈ K) :
    convexProj K x = x := by
  have h := convexProj_inner_le ⟨x, hx⟩ hc hK x hx
  have h0 : ‖x - convexProj K x‖ ^ 2 ≤ 0 := by rwa [← real_inner_self_eq_norm_sq]
  have : ‖x - convexProj K x‖ = 0 := by nlinarith [norm_nonneg (x - convexProj K x)]
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this.symm

lemma dist_convexProj_le (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (x y : F) :
    dist (convexProj K x) (convexProj K y) ≤ dist x y := by
  have hpK := convexProj_mem hne hc hK x
  have hqK := convexProj_mem hne hc hK y
  have h1 := convexProj_inner_le hne hc hK x hqK
  have h2 := convexProj_inner_le hne hc hK y hpK
  set p := convexProj K x
  set q := convexProj K y
  have e : inner ℝ (x - p) (q - p) + inner ℝ (y - q) (p - q) =
      ‖p - q‖ ^ 2 - inner ℝ (x - y) (p - q) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  have key : ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by
    linarith [real_inner_le_norm (x - y) (p - q)]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (p - q), norm_nonneg (x - y)]

lemma lipschitzWith_convexProj (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) :
    LipschitzWith 1 (convexProj K) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one, one_mul] using dist_convexProj_le hne hc hK x y

lemma continuous_convexProj (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) :
    Continuous (convexProj K) :=
  (lipschitzWith_convexProj hne hc hK).continuous

end

end NullPenrose.Degree
