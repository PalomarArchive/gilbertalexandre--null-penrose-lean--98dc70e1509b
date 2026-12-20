module

public import NullPenrose.Restart.CornerComposition

/-!
# Principal jet variations when the normal second-order coefficient vanishes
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

variable {v p : E} {n : ℕ} {f g : E → F} {q r : E → G}

theorem J_bilinear {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] G →L[ℝ] H) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (h : Matches n v f g p)
    (h' : ∀ k < n, J k v q p = J k v r p) :
    J n v (fun t => L (f t) (q t)) p - J n v (fun t => L (g t) (r t)) p =
      L (f p) (J n v q p - J n v r p) := by
  cases n with
  | zero =>
    change L (f p) (q p) - L (g p) (r p) = L (f p) (q p - r p)
    rw [h.val, map_sub]
  | succ n =>
    have hL : ContDiff ℝ ∞ (fun z : F × G => L z.1 z.2) := by fun_prop
    have hm : Matches n v q r p := fun k hk => h' k (Nat.lt_succ_of_le hk)
    have hc := J_comp_top hL (hf.prodMk hq) (hg.prodMk hr)
      ((h.mono (Nat.le_succ _)).prod hm hf hg hq hr)
    rw [J_prod hf hq, J_prod hg hr, h _ le_rfl, Prod.mk_sub_mk, sub_self,
      (L.isBoundedBilinearMap.hasFDerivAt _).fderiv, IsBoundedBilinearMap.deriv_apply] at hc
    simpa only [map_zero, zero_apply, add_zero] using! hc

variable {a b : E → ℝ}

theorem D_smul (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (v : E) :
    D v (fun t => a t • f t) = fun t => a t • D v f t + D v a t • f t := by
  funext t
  unfold D
  rw [((ha.differentiable (by simp) t).hasFDerivAt.fun_smul
    (hf.differentiable (by simp) t).hasFDerivAt).fderiv]
  rfl

/-- A characteristic coefficient kills the putative highest derivative. One
order down, the surviving term is its first derivative times the next jet. -/
theorem J_degenerate (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : Matches n v a b p)
    (hz : a p = 0) (h' : ∀ k, k+1 < n → J k v f p = J k v g p) :
    J n v (fun t => a t • f t) p - J n v (fun t => b t • g t) p =
      (n : ℝ) • D v a p • (J (n-1) v f p - J (n-1) v g p) := by
  induction n generalizing f g with
  | zero =>
    change a p • f p - b p • g p = _
    rw [← h.val, hz]
    simp
  | succ n ih =>
    have h₁ := ih (D_smooth hf v) (D_smooth hg v) (h.mono (Nat.le_succ _))
      (fun k hk => h' (k+1) (Nat.succ_lt_succ hk))
    have h₂ := J_bilinear (ContinuousLinearMap.lsmul ℝ ℝ (E := F))
      (D_smooth ha v) (D_smooth hb v) hf hg h.shift
      (fun k hk => h' k (Nat.succ_lt_succ hk))
    change J n v (D v (fun t => a t • f t)) p - J n v (D v (fun t => b t • g t)) p = _
    rw [D_smul ha hf, D_smul hb hg, J_add (ha.fun_smul (D_smooth hf v)) ((D_smooth ha v).fun_smul hf),
      J_add (hb.fun_smul (D_smooth hg v)) ((D_smooth hb v).fun_smul hg), add_sub_add_comm, h₁]
    change J n v (fun t => D v a t • f t) p - J n v (fun t => D v b t • g t) p =
      D v a p • (J n v f p - J n v g p) at h₂
    rw [h₂, Nat.cast_succ, add_smul, one_smul, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ k => rfl

end Reduction

end

end NullPenrose.Characteristic.Goursat
