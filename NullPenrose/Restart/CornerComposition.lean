module

public import NullPenrose.Restart.CornerCrossing

/-!
# The linear dependence of a differentiated composition on its highest jet
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

namespace Reduction

open Transverse

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Derivatives along a fixed coordinate or any constant vector. -/
abbrev J (n : ℕ) (v : E) (f : E → F) (p : E) := (D v)^[n] f p

def Matches (n : ℕ) (v : E) (f g : E → F) (p : E) : Prop :=
  ∀ k ≤ n, J k v f p = J k v g p

variable {v p : E} {f g : E → F} {n : ℕ}

theorem Matches.val (h : Matches n v f g p) : f p = g p := h 0 (Nat.zero_le n)

theorem Matches.mono (h : Matches n v f g p) {m : ℕ} (hm : m ≤ n) :
    Matches m v f g p := fun k hk => h k (hk.trans hm)

theorem Matches.shift (h : Matches (n+1) v f g p) :
    Matches n v (D v f) (D v g) p := fun k hk => h (k+1) (Nat.succ_le_succ hk)

theorem Matches.refl (f : E → F) : Matches n v f f p := fun _ _ => rfl

theorem J_prod (hf : ContDiff ℝ ∞ f) {q : E → G} (hq : ContDiff ℝ ∞ q)
    (n : ℕ) (v p : E) :
    J n v (fun t => (f t, q t)) p = (J n v f p, J n v q p) := by
  induction n generalizing f q with
  | zero => rfl
  | succ n ih =>
    have h : D v (fun t => (f t, q t)) = fun t => (D v f t, D v q t) := by
      funext t
      unfold D
      rw [(((hf.differentiable (by simp) t).hasFDerivAt).prodMk
        (hq.differentiable (by simp) t).hasFDerivAt).fderiv]
      rfl
    simpa only [J, Function.iterate_succ_apply, h] using
      ih (D_smooth hf v) (D_smooth hq v)

theorem Matches.prod (h : Matches n v f g p) {q r : E → G} (h' : Matches n v q r p)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    Matches n v (fun t => (f t,q t)) (fun t => (g t,r t)) p := by
  intro k hk
  rw [J_prod hf hq, J_prod hg hr, h k hk, h' k hk]

def prolong (L : F → G) (z : F × F) := fderiv ℝ L z.1 z.2

theorem prolong_smooth {L : F → G} (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (prolong L) :=
  ((hL.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd

theorem prolong_derivative {L : F → G} (hL : ContDiff ℝ ∞ L) (z : F × F) (w : F) :
    fderiv ℝ (prolong L) z (0,w) = fderiv ℝ L z.1 w := by
  have h := (prolong_smooth hL).differentiable (by simp) (z.1,z.2+(0:ℝ) • w)
  have hp := (hasDerivAt_const (0:ℝ) z.1).prodMk
    ((hasDerivAt_const (0:ℝ) z.2).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const w))
  have he := (h.hasFDerivAt.comp_hasDerivAt (0:ℝ) hp).deriv
  let A := fderiv ℝ L z.1
  have he' := (A.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const (0:ℝ) z.2).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const w))).deriv
  simpa only [Function.comp_def, prolong, A, one_smul, zero_smul, add_zero, Prod.eta, zero_add] using
    he.symm.trans he'

theorem D_comp {L : F → G} (hL : ContDiff ℝ ∞ L) (hf : ContDiff ℝ ∞ f) (v : E) :
    D v (L ∘ f) = prolong L ∘ fun t => (f t,D v f t) := by
  funext x
  unfold D
  rw [fderiv_comp x (hL.differentiable (by simp) _) (hf.differentiable (by simp) x)]
  rfl

/-- All terms nonlinear in derivatives of the inner function cancel when
its two jets agree to the preceding order. -/
theorem J_comp_top {L : F → G} (hL : ContDiff ℝ ∞ L) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : Matches n v f g p) :
    J (n+1) v (L ∘ f) p - J (n+1) v (L ∘ g) p =
      fderiv ℝ L (f p) (J (n+1) v f p - J (n+1) v g p) := by
  induction n generalizing F with
  | zero =>
    change D v (L ∘ f) p - D v (L ∘ g) p = _
    rw [D_comp hL hf, D_comp hL hg, map_sub]
    simp only [Function.comp_apply, prolong, h.val]
    rfl
  | succ n ih =>
    have h' := (h.mono (Nat.le_succ _)).prod h.shift hf hg (D_smooth hf v) (D_smooth hg v)
    have he := ih (prolong_smooth hL) (hf.prodMk (D_smooth hf v))
      (hg.prodMk (D_smooth hg v)) h'
    rw [J_prod hf (D_smooth hf v), J_prod hg (D_smooth hg v),
      h (n+1) le_rfl, Prod.mk_sub_mk, sub_self, prolong_derivative hL] at he
    change J (n+1) v (D v (L ∘ f)) p - J (n+1) v (D v (L ∘ g)) p = _
    rw [D_comp hL hf, D_comp hL hg]
    exact he

theorem Matches.comp (h : Matches n v f g p) {L : F → G} (hL : ContDiff ℝ ∞ L)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Matches n v (L ∘ f) (L ∘ g) p := by
  intro k hk
  cases k with
  | zero => exact congrArg L h.val
  | succ k =>
    apply sub_eq_zero.mp
    rw [J_comp_top hL hf hg (h.mono (Nat.le_of_succ_le hk)), h _ hk, sub_self, map_zero]

theorem J_linear (L : F →L[ℝ] G) (hf : ContDiff ℝ ∞ f) (k : ℕ) (v p : E) :
    J k v (fun x => L (f x)) p = L (J k v f p) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have h : D v (fun x => L (f x)) = fun x => L (D v f x) := by
      funext x
      unfold D
      rw [show fderiv ℝ (fun x => L (f x)) x = L.comp (fderiv ℝ f x) from
        (L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    simpa only [J, Function.iterate_succ_apply, h] using ih (D_smooth hf v)

theorem J_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (v p : E) :
    J k v (fun x => f x + g x) p = J k v f p + J k v g p := by
  let L := ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F
  exact (J_linear L (hf.prodMk hg) k v p).trans (congrArg L (J_prod hf hg k v p))

theorem J_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (v p : E) :
    J k v (fun x => f x - g x) p = J k v f p - J k v g p := by
  let L := ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F
  exact (J_linear L (hf.prodMk hg) k v p).trans (congrArg L (J_prod hf hg k v p))

end Reduction

end

end NullPenrose.Characteristic.Goursat
