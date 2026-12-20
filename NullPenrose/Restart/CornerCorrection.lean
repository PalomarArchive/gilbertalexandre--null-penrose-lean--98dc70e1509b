module

public import NullPenrose.Restart.CornerWave
public import NullPenrose.Restart.CornerTransport

/-!
# Preservation of opposite characteristic jets by the normal correction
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

theorem J_zero (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (v p : E) : J k v (fun _ => (0 : F)) p = 0 :=
  J_linear (0 : E →L[ℝ] F) contDiff_id k v p

/-- A homogeneous corner jet stays zero along the formal transport recursion. -/
theorem ode_jet {A : E → F →L[ℝ] F} {B U : E → F} (ha : ContDiff ℝ ∞ A)
    (hb : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ U) {v p : E} (hi : U p = 0)
    (he : D v U = fun x => A x (U x) + B x)
    (n : ℕ) (h : ∀ k < n, J k v B p = 0) : J n v U p = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact hi
    | succ k =>
      have hz : Matches k v U (fun _ => 0) p := by
        intro j hj
        rw [J_zero]
        exact ih j (Nat.lt_succ_of_le hj) (fun i hh => h i (by omega))
      have hl : ContDiff ℝ ∞ (fun y : (F →L[ℝ] F) × F => y.1 y.2) := by fun_prop
      have hm := ((Matches.refl A).prod hz ha ha hu contDiff_const).comp hl
        (ha.prodMk hu) (ha.prodMk contDiff_const)
      have hm' : J k v (fun z => A z (U z)) p = 0 := by
        have h' := hm k le_rfl
        simpa only [comp_def, map_zero, J_zero] using h'
      change J k v (D v U) p = _
      rw [he, J_add (ha.clm_apply hu) hb, h k (Nat.lt_succ_self _), hm', add_zero]

theorem generator_derivative {Y : ℝ × E → F} (h : ContDiff ℝ ∞ Y) (s : ℝ) (x : E) :
    HasDerivAt (fun t => Y (t,x)) (D (1,0) Y (s,x)) s :=
  (h.differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

theorem generator_jet {Y : ℝ × E → F} (h : ContDiff ℝ ∞ Y) (k : ℕ) (x : E) :
    J k (1,0) Y (0,x) = iteratedDeriv k (fun t => Y (t,x)) 0 := by
  simpa [J,Prod.smul_mk,Prod.mk_add_mk] using (iterated_line h (0,x) (1,0) k 0).symm

variable {f g : Tube E → F}

theorem jetU_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (z : ℝ × E) :
    jetU k (fun p => f p + g p) z = jetU k f z + jetU k g z := by
  rw [jetU_eq (show ContDiff ℝ ∞ (fun p => f p + g p) from hf.add hg), jetU_eq hf, jetU_eq hg]
  exact J_add hf hg _ _ _

theorem jetV_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (z : ℝ × E) :
    jetV k (fun p => f p + g p) z = jetV k f z + jetV k g z := by
  rw [jetV_eq (show ContDiff ℝ ∞ (fun p => f p + g p) from hf.add hg), jetV_eq hf, jetV_eq hg]
  exact J_add hf hg _ _ _

theorem jetU_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (z : ℝ × E) :
    jetU k (fun p => f p - g p) z = jetU k f z - jetU k g z := by
  rw [jetU_eq (show ContDiff ℝ ∞ (fun p => f p - g p) from hf.sub hg), jetU_eq hf, jetU_eq hg]
  exact J_sub hf hg _ _ _

theorem jetV_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (z : ℝ × E) :
    jetV k (fun p => f p - g p) z = jetV k f z - jetV k g z := by
  rw [jetV_eq (show ContDiff ℝ ∞ (fun p => f p - g p) from hf.sub hg), jetV_eq hf, jetV_eq hg]
  exact J_sub hf hg _ _ _

theorem jetV_term (m k : ℕ) {Y : ℝ × E → F} (hy : ContDiff ℝ ∞ Y) (u : ℝ) (x : E)
    (h : J k (1,0) Y (0,x) = 0) : jetV k (term m Y 1) (u,x) = 0 := by
  rw [generator_jet hy] at h
  let c := (1^m : ℝ)⁻¹ * (cutoff (1*u) * (1*u)^m) * (m.factorial:ℝ)⁻¹
  have he : (fun t => term m Y 1 (u,t,x)) = fun t => c • Y (t,x) := by
    funext t
    change (1^m : ℝ)⁻¹ • ((cutoff (1*u) * (1*u)^m) • ((m.factorial:ℝ)⁻¹ • Y (t,x))) = _
    rw [smul_smul, smul_smul]
  change iteratedDeriv k (fun t => term m Y 1 (u,t,x)) 0 = _
  rw [he, iteratedDeriv_fun_const_smul_field, h, smul_zero]

theorem opposite_zeros (hf : ContDiff ℝ ∞ f) {k : ℕ} (h : jetV k f = 0)
    (m : ℕ) (x : E) : J k (1,0) (jetU m f) (0,x) = 0 := by
  rw [generator_jet (jetU_smooth hf m), mixed hf, h]
  exact (generator_jet (Y := fun _ => (0:F)) contDiff_const m x).symm.trans
    (J_zero F m ((1:ℝ), (0:E)) (0,x))

namespace Wave

variable [CompleteSpace F] (W : Wave E F)

/-- The transport solve that cancels a residual derivative while staying flat
through every order already enforced on the other characteristic hypersurface. -/
theorem solve_correction (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ U : ℝ × E → F, ContDiff ℝ ∞ U ∧
      (∀ z, (2:ℝ) • D (1,0) U z =
        W.matrix n f z (U z) + jetU n (W.op f) z) ∧
      ∀ k, (∀ j < k, jetV j (W.op f) = 0) → ∀ x, J k (1,0) U (0,x) = 0 := by
  let A := fun z => (2:ℝ)⁻¹ • W.matrix n f z
  let B := fun z => (2:ℝ)⁻¹ • jetU n (W.op f) z
  have ha : ContDiff ℝ ∞ A := contDiff_const.fun_smul (W.matrix_smooth hf n)
  have hb : ContDiff ℝ ∞ B :=
    contDiff_const.fun_smul (jetU_smooth (W.op_smooth hf) n)
  obtain ⟨U, hu, hi, he⟩ := Transport.solve ha hb
    (Y := fun _ => (0:F)) contDiff_const
  have hd : D (1,0) U = fun z => A z (U z) + B z := by
    funext z
    exact (generator_derivative hu z.1 z.2).unique (he z.1 z.2)
  refine ⟨U,hu,fun z => ?_,fun k hk x => ?_⟩
  · rw [hd]
    change (2:ℝ) • ((2:ℝ)⁻¹ • W.matrix n f z (U z) + (2:ℝ)⁻¹ • jetU n (W.op f) z) = _
    rw [← smul_add, smul_inv_smul₀ (by norm_num)]
  · apply ode_jet ha hb hu (hi x) hd k
    intro j hj
    let L := (2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ F
    exact (J_linear L (jetU_smooth (W.op_smooth hf) n) j (1,0) (0,x)).trans
      (by rw [opposite_zeros (W.op_smooth hf) (hk j hj), map_zero])

theorem step (hf : ContDiff ℝ ∞ f) (hc : W.NullLeg f) (n : ℕ) :
    ∃ g, ContDiff ℝ ∞ g ∧ Through (n+1) f g ∧ jetU (n+1) (W.op g) = 0 ∧
      ∀ k, (∀ j < k, jetV j (W.op f) = 0) → jetV k g = jetV k f := by
  obtain ⟨U, hu, he, hz⟩ := W.solve_correction hf (n+1)
  let T := term (n+2) U 1
  let G := fun p => f p + T p
  have ht : ContDiff ℝ ∞ T := term_smooth _ hu _
  have hg : ContDiff ℝ ∞ G := hf.add ht
  have hs (k : ℕ) (z : ℝ × E) :
      jetU k G z = jetU k f z + if k = n+2 then U z else 0 := by
    rw [show G = fun p => f p + T p from rfl, jetU_add hf ht]
    exact congrArg (jetU k f z + ·) (term_jet _ _ U le_rfl z)
  have hm : Through (n+1) f G := by
    rw [through_iff hf hg]
    intro k hk
    funext z
    rw [hs, ite_eq_right (by omega), add_zero]
  refine ⟨G, hg, hm, ?_, fun k hk => ?_⟩
  · have hj : jetU (n+2) G = fun z => jetU (n+2) f z + U z := by
      funext z
      rw [hs, ite_eq_left rfl]
    funext z
    have h := W.variation hf hg hm hc z
    have hd : D (1,0) (jetU (n+2) G) z = D (1,0) (jetU (n+2) f) z + D (1,0) U z := by
      rw [hj]
      exact J_add (jetU_smooth hf _) hu 1 _ _
    rw [hd, hj, sub_add_cancel_left, sub_add_cancel_left, map_neg, smul_neg,
      he, sub_neg_eq_add, neg_add_cancel_left] at h
    exact sub_eq_self.mp h
  · funext z
    unfold G
    rw [jetV_add hf ht, jetV_term _ _ hu z.1 z.2 (hz k hk z.2), add_zero]

end Wave

end Reduction

end

end NullPenrose.Characteristic.Goursat
