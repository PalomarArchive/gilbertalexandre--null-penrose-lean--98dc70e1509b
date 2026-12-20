module

public import NullPenrose.Restart.CornerCorrection

/-!
# Borel extension without angular or affine support restrictions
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

theorem locally_finite {f : ℕ → ℝ × E → F}
    (h : ∀ (n : ℕ) z, ‖z‖ ≤ n → f n z = 0) {p : Tube E} {N : ℕ} (hp : ‖p.2‖ < N) :
    (fun x => ∑' n, term n (f n) 1 x) =ᶠ[𝓝 p]
      (fun x => ∑ n ∈ Finset.range N, term n (f n) 1 x) := by
  have he : Continuous fun x : Tube E => ‖x.2‖ := by fun_prop
  filter_upwards [he.continuousAt.eventually (gt_mem_nhds hp)] with x hx
  refine tsum_eq_sum fun n hn => ?_
  have hN : N ≤ n := Nat.le_of_not_gt (by simpa using hn)
  have hz := h n x.2 ((show ‖x.2‖ < N from hx).le.trans (by exact_mod_cast hN))
  change (1^n : ℝ)⁻¹ • ((cutoff (1*x.1) * (1*x.1)^n) • ((n.factorial:ℝ)⁻¹ • f n x.2)) = _
  rw [hz,smul_zero,smul_zero,smul_zero]

theorem local_extension {f : ℕ → ℝ × E → F} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (h : ∀ (n : ℕ) z, ‖z‖ ≤ n → f n z = 0) :
    ∃ G : Tube E → F, ContDiff ℝ ∞ G ∧ (∀ k, jetU k G = f k) ∧
      ∀ k, (∀ n x, J k (1,0) (f n) (0,x) = 0) → jetV k G = 0 := by
  let g := fun n => term n (f n) 1
  have hg (n) : ContDiff ℝ ∞ (g n) := term_smooth _ (hf n) _
  refine ⟨fun x => ∑' n, g n x, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    obtain ⟨N,hN⟩ := exists_nat_gt ‖p.2‖
    have hsum : ContDiff ℝ ∞ (fun x => ∑ n ∈ Finset.range N, g n x) :=
      ContDiff.sum fun n _ => hg n
    exact hsum.contDiffAt.congr_of_eventuallyEq (locally_finite h hN)
  · intro k
    funext z
    obtain ⟨N,hN⟩ := exists_nat_gt (max ‖z‖ (k:ℝ))
    have hN' := (le_max_left _ _).trans_lt hN
    have hk : k < N := by exact_mod_cast (le_max_right _ _).trans_lt hN
    have hs : Tendsto (fun s : ℝ => (s,z)) (𝓝 0) (𝓝 (0,z)) := by
      exact tendsto_id.prodMk_nhds tendsto_const_nhds
    unfold jetU
    refine Eq.trans (((locally_finite h (p := (0,z)) hN').comp_tendsto hs).iteratedDeriv_eq k) ?_
    simp only [Function.comp_def]
    change iteratedDeriv k (fun s => ∑ n ∈ Finset.range N, g n (s,z)) 0 = _
    rw [iteratedDeriv_fun_sum (f := fun n s => g n (s,z))
      (fun n _ => ((hg n).comp (by fun_prop)).contDiffAt.of_le (by simp))]
    simp [g,term_jet _ _ _ (le_refl 1), hk]
  · intro k hzero
    funext z
    obtain ⟨N,hN⟩ := exists_nat_gt ‖((0:ℝ),z.2)‖
    have hs : Tendsto (fun s : ℝ => (z.1,s,z.2)) (𝓝 0) (𝓝 (z.1,0,z.2)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    unfold jetV
    refine Eq.trans (((locally_finite h (p := (z.1,0,z.2)) hN).comp_tendsto hs).iteratedDeriv_eq k) ?_
    simp only [Function.comp_def]
    change iteratedDeriv k (fun s => ∑ n ∈ Finset.range N, g n (z.1,s,z.2)) 0 = _
    rw [iteratedDeriv_fun_sum (f := fun n s => g n (z.1,s,z.2))
      (fun n _ => ((hg n).comp (by fun_prop)).contDiffAt.of_le (by simp))]
    exact Finset.sum_eq_zero fun n _ => jetV_term n k (hf n) z.1 z.2 (hzero n z.2)

theorem scaled_zeros {f : E → F} {a : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a)
    {v p : E} {k : ℕ} (h : ∀ j ≤ k, J j v f p = 0) :
    J k v (fun t => a t • f t) p = 0 := by
  have hm : Matches k v f (fun _ => 0) p := by
    intro j hj
    rw [J_zero, h j hj]
  have hL : ContDiff ℝ ∞ (fun z : ℝ × F => z.1 • z.2) := by fun_prop
  have h' := ((Matches.refl a).prod hm ha ha hf contDiff_const).comp hL
    (ha.prodMk hf) (ha.prodMk contDiff_const)
  simpa only [comp_def, smul_zero, J_zero] using h' k le_rfl

variable [FiniteDimensional ℝ E]

def exhaust (n : ℕ) : ContDiffBump (0 : ℝ × E) where
  rIn := n+1
  rOut := n+2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

variable [CompleteSpace F]

/-- A decomposition into compact summands and a locally finite remainder
removes the global boundedness restriction on the Taylor coefficients.
Vanishing jets transverse to the other leg are retained at every stage. -/
theorem extend_family {f : ℕ → ℝ × E → F} (hf : ∀ n, ContDiff ℝ ∞ (f n)) :
    ∃ G : Tube E → F, ContDiff ℝ ∞ G ∧ (∀ k, jetU k G = f k) ∧
      ∀ k, (∀ j ≤ k, ∀ n x, J j (1,0) (f n) (0,x) = 0) → jetV k G = 0 := by
  let a := fun n z => exhaust (E := E) n z • f n z
  let b := fun n z => f n z - a n z
  have ha (n) : ContDiff ℝ ∞ (a n) := (exhaust (E := E) n).contDiff.fun_smul (hf n)
  have hb (n) : ContDiff ℝ ∞ (b n) := (hf n).sub (ha n)
  have hc (n) : HasCompactSupport (a n) := (exhaust (E := E) n).hasCompactSupport.smul_right
  have hl (n : ℕ) (z : ℝ × E) (hz : ‖z‖ ≤ n) : b n z = 0 := by
    have he : exhaust (E := E) n z = 1 := (exhaust (E := E) n).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.trans (le_add_of_nonneg_right zero_le_one))
    simp only [b,a,he,one_smul,sub_self]
  obtain ⟨G,hG,hGu,hGv⟩ := Transverse.extend ha hc
  obtain ⟨H,hH,hHu,hHv⟩ := local_extension hb hl
  refine ⟨fun p => G p + H p, hG.add hH, ?_, ?_⟩
  · intro k
    funext z
    rw [jetU_add hG hH, hHu, show jetU k G z = a k z from hGu k z]
    unfold b
    abel
  intro k hk
  have hz (n) (x) : J k (1,0) (a n) (0,x) = 0 :=
    scaled_zeros (hf n) (exhaust (E := E) n).contDiff (fun j hj => hk j hj n x)
  have hh : jetV k H = 0 := by
    apply hHv k
    intro n x
    rw [show b n = fun z => f n z - a n z by rfl, J_sub (hf n) (ha n),
      hz n x, hk k le_rfl, sub_zero]
  funext z
  rw [jetV_add hG hH, hh, Pi.zero_apply, add_zero]
  have ht := hGv k (0,z.2) (1,0) (fun n => by
    simpa [Prod.smul_mk, Prod.mk_add_mk] using (generator_jet (ha n) k z.2).symm.trans
      (hz n z.2)) z.1
  simpa [jetV, Prod.smul_mk, Prod.mk_add_mk] using ht

end Reduction

end

end NullPenrose.Characteristic.Goursat
