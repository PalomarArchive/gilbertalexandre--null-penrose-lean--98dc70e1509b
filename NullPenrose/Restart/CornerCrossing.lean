module

public import NullPenrose.Restart.CornerTaylor

/-!
# Commutation of all transverse jets on two crossing hypersurfaces
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff


namespace Transverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def D (v : E) (f : E → F) (p : E) := fderiv ℝ f p v

section

variable {f : E → F} (hf : ContDiff ℝ ∞ f)
include hf

theorem D_smooth (v : E) : ContDiff ℝ ∞ (D v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem D_iterate_smooth (v : E) (k : ℕ) : ContDiff ℝ ∞ ((D v)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact D_smooth ih _

theorem D_comm (u v : E) : D u (D v f) = D v (D u f) := by
  funext p
  have hg := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hd (w : E) :=
    ((hg p).hasFDerivAt.clm_apply (hasFDerivAt_const w p (𝕜 := ℝ))).fderiv
  unfold D
  rw [hd,hd]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _

theorem D_iterate (u v : E) (k : ℕ) :
    D u ((D v)^[k] f) = (D v)^[k] (D u f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',D_comm (D_iterate_smooth hf v k),
      ih,Function.iterate_succ_apply']

theorem D_iterate_comm (u v : E) (k l : ℕ) :
    (D u)^[k] ((D v)^[l] f) = (D v)^[l] ((D u)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,D_iterate (D_iterate_smooth hf u k),
      Function.iterate_succ_apply']


theorem iterated_line (p v : E) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun t : ℝ => f (p+t • v)) s = (D v)^[k] f (p+s • v) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv k (fun t : ℝ => f (p+t • v)) =
      fun t => (D v)^[k] f (p+t • v) from funext ih,Function.iterate_succ_apply']
    have h := (hasDerivAt_const s p).fun_add ((hasDerivAt_id' s).smul_const v)
    have hd := (((D_iterate_smooth hf v k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      _ h).deriv
    simpa only [one_smul,zero_add] using! hd

end

abbrev Tube (E : Type*) := ℝ × ℝ × E

def jetU (k : ℕ) (g : Tube E → F) (z : ℝ × E) :=
  iteratedDeriv k (fun t => g (t,z)) 0

def jetV (k : ℕ) (g : Tube E → F) (z : ℝ × E) :=
  iteratedDeriv k (fun t => g (z.1,t,z.2)) 0

def eU (E : Type*) [Zero E] : Tube E := (1,0,0)
def eV (E : Type*) [Zero E] : Tube E := (0,1,0)

section

variable {g : Tube E → F} (hg : ContDiff ℝ ∞ g)
include hg

theorem jetU_eq (k : ℕ) (z : ℝ × E) :
    jetU k g z = (D (eU E))^[k] g (0,z) := by
  rcases z with ⟨s,x⟩
  simpa [eU,jetU,Prod.mk_add_mk,Prod.smul_mk] using
    iterated_line hg (0,s,x) (eU E) k 0

theorem jetV_eq (k : ℕ) (z : ℝ × E) :
    jetV k g z = (D (eV E))^[k] g (z.1,0,z.2) := by
  simpa [eV,jetV,Prod.mk_add_mk,Prod.smul_mk] using
    iterated_line hg (z.1,0,z.2) (eV E) k 0

theorem jetU_smooth (k : ℕ) : ContDiff ℝ ∞ (jetU k g) := by
  rw [show jetU k g = fun z => (D (eU E))^[k] g (0,z) from funext (jetU_eq hg k)]
  exact (D_iterate_smooth hg _ _).comp (contDiff_const.prodMk contDiff_id)

theorem jetV_smooth (k : ℕ) : ContDiff ℝ ∞ (jetV k g) := by
  rw [show jetV k g = fun z => (D (eV E))^[k] g (z.1,0,z.2) from funext (jetV_eq hg k)]
  exact (D_iterate_smooth hg _ _).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

theorem mixed (k l : ℕ) (x : E) :
    iteratedDeriv l (fun v => jetU k g (v,x)) 0 =
      iteratedDeriv k (fun u => jetV l g (u,x)) 0 := by
  simp only [jetU_eq hg,jetV_eq hg]
  exact ((jetV_eq (D_iterate_smooth hg (eU E) k) l (0,x)).trans
    (congrFun (D_iterate_comm hg (eV E) (eU E) l k) (0,0,x))).trans
      (jetU_eq (D_iterate_smooth hg (eV E) l) k (0,x)).symm

end


/-- One sequence of transverse derivatives. The angular support and the
affine interval can be enlarged in advance to obtain these compact data. -/
structure Leg (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  jet : ℕ → ℝ × E → F
  smooth : ∀ k, ContDiff ℝ ∞ (jet k)
  confined : ∃ K : Set (ℝ × E), IsCompact K ∧ ∀ k, support (jet k) ⊆ K

def Compatible (L R : Leg E F) : Prop :=
  ∀ k l x, iteratedDeriv l (fun v => L.jet k (v,x)) 0 =
    iteratedDeriv k (fun u => R.jet l (u,x)) 0

theorem Leg.compact (L : Leg E F) (k : ℕ) : HasCompactSupport (L.jet k) := by
  obtain ⟨K,hK,h⟩ := L.confined
  exact HasCompactSupport.of_support_subset_isCompact hK (h k)

variable [CompleteSpace F]

theorem first_leg (L : Leg E F) :
    ∃ G : Tube E → F, ContDiff ℝ ∞ G ∧ (∀ k, jetU k G = L.jet k) ∧
      ∀ k, HasCompactSupport (jetV k G) := by
  obtain ⟨g,hg,h₁,h₂⟩ := extend L.smooth L.compact
  let G := fun z : Tube E => cutoff z.1 • g z
  refine ⟨G,(cutoff.contDiff.comp contDiff_fst).smul hg,?_,?_⟩
  · intro k
    funext z
    have he : (fun u => G (u,z)) =ᶠ[𝓝 0] (fun u => g (u,z)) := by
      filter_upwards [cutoff.eventuallyEq_one] with u hu
      change cutoff u = 1 at hu
      simp [G,hu]
    exact (he.iteratedDeriv_eq k).trans (h₁ k z)
  · obtain ⟨K,hK,h⟩ := L.confined
    intro k
    apply HasCompactSupport.of_support_subset_isCompact
      (cutoff.hasCompactSupport.prod (hK.image continuous_snd))
    rintro ⟨u,x⟩ hux
    by_contra hn
    have hz (v : ℝ) : G (u,v,x) = 0 := by
      by_cases hu : cutoff u = 0
      · simp [G,hu]
      have hv : (v,x) ∉ K := fun hv => hn ⟨subset_tsupport _ hu,⟨_,hv,rfl⟩⟩
      have hf (m : ℕ) : L.jet m (v,x) = 0 := by
        by_contra hm
        exact hv (h m hm)
      have hg' := h₂ 0 (v,x) 0 (by intro m; simp [hf]) u
      simp only [iteratedDeriv_zero,smul_zero,add_zero] at hg'
      simp [G,hg']
    exact hux (show iteratedDeriv k (fun v => G (u,v,x)) 0 = 0 by simp [hz])


/-- Borel extension for two independent characteristic legs, including
the converse corner compatibility condition for every mixed order. -/
theorem crossing (L R : Leg E F) :
    (∃ G : Tube E → F, ContDiff ℝ ∞ G ∧ (∀ k, jetU k G = L.jet k) ∧
      (∀ l, jetV l G = R.jet l)) ↔ Compatible L R := by
  constructor
  · rintro ⟨G,hG,hu,hv⟩ k l x
    rw [← hu,← hv]
    exact mixed hG k l x
  intro h
  obtain ⟨G,hG,hu,hv⟩ := first_leg L
  let J := fun l => R.jet l - jetV l G
  have hs (l : ℕ) : ContDiff ℝ ∞ (J l) := (R.smooth l).sub (jetV_smooth hG l)
  have hc (l : ℕ) : HasCompactSupport (J l) := (R.compact l).sub (hv l)
  obtain ⟨A,hA,h₁,h₂⟩ := extend hs hc
  let H := fun z : Tube E => A (z.2.1,z.1,z.2.2)
  have hH : ContDiff ℝ ∞ H := hA.comp
    (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd))
  have hz (k l : ℕ) (x : E) : iteratedDeriv k (fun t => J l (t,x)) 0 = 0 := by
    have hr : ContDiff ℝ ∞ (fun t => R.jet l (t,x)) := (R.smooth l).comp (by fun_prop)
    have hd : ContDiff ℝ ∞ (fun t => jetV l G (t,x)) := (jetV_smooth hG l).comp (by fun_prop)
    simp only [J,Pi.sub_apply]
    rw [iteratedDeriv_fun_sub (hr.contDiffAt.of_le (by simp)) (hd.contDiffAt.of_le (by simp)),
      ← mixed hG,hu,h k l x,sub_self]
  have hz' (k : ℕ) (v : ℝ) (x : E) : iteratedDeriv k (fun u => H (u,v,x)) 0 = 0 := by
    have hj : ∀ l, iteratedDeriv k (fun t : ℝ => J l ((0,x)+t • ((1:ℝ),(0:E)))) 0 = 0 := by
      intro l
      simpa [Prod.smul_mk,Prod.mk_add_mk] using! hz k l x
    simpa [H,Prod.smul_mk,Prod.mk_add_mk] using! h₂ k _ _ hj v
  refine ⟨G+H,hG.add hH,?_,?_⟩
  · intro k
    funext z
    rcases z with ⟨v,x⟩
    have hg : ContDiff ℝ ∞ (fun t => G (t,v,x)) := hG.comp (by fun_prop)
    have hh : ContDiff ℝ ∞ (fun t => H (t,v,x)) := hH.comp (by fun_prop)
    rw [← hu]
    simp only [jetU,Pi.add_apply]
    rw [iteratedDeriv_fun_add (hg.contDiffAt.of_le (by simp)) (hh.contDiffAt.of_le (by simp)),
      hz',add_zero]
  · intro l
    funext z
    rcases z with ⟨u,x⟩
    have hg : ContDiff ℝ ∞ (fun t => G (u,t,x)) := hG.comp (by fun_prop)
    have hh : ContDiff ℝ ∞ (fun t => H (u,t,x)) := hH.comp (by fun_prop)
    simp only [jetV,Pi.add_apply]
    rw [iteratedDeriv_fun_add (hg.contDiffAt.of_le (by simp)) (hh.contDiffAt.of_le (by simp))]
    change jetV l G (u,x) + iteratedDeriv l (fun t => A (t,u,x)) 0 = _
    rw [h₁]
    exact add_sub_cancel _ _

end Transverse

end

end NullPenrose.Characteristic.Goursat
