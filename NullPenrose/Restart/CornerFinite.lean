module

public import NullPenrose.Restart.CornerPrepared

/-!
# The compact E5 source in the normalized Cauchy system
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Rapid (g : ℝ → E → F) : Prop :=
  ∀ k N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ p, ‖iteratedFDeriv ℝ k (g ε) p‖ ≤ C * ε^N

variable {g : ℝ → E → F}

theorem Rapid.precomp (h : Rapid g) (hg : ∀ ε, ContDiff ℝ ∞ (g ε))
    (A : G →L[ℝ] E) : Rapid (fun ε => g ε ∘ A) := by
  intro k N
  obtain ⟨C,hC,hb⟩ := h k N
  refine ⟨C * ‖A‖^k,by positivity,?_⟩
  intro ε hε p
  rw [A.iteratedFDeriv_comp_right (hg ε) p (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hb ε hε _) (by positivity)

theorem Rapid.weight {a : E → ℝ} (h : Rapid g) (hg : ∀ ε, ContDiff ℝ ∞ (g ε))
    (ha : ContDiff ℝ ∞ a) {K : Set E} (hk : IsCompact K)
    (hs : ∀ ε > 0, Function.support (g ε) ⊆ K) :
    Rapid (fun ε p => a p • g ε p) := by
  intro k N
  choose C hC hb using fun j => h j N
  choose M hm using fun j : ℕ => hk.exists_bound_of_continuousOn
    (ha.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  let B := ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * |M i| * C (k-i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hC _)
  refine ⟨B,hB,?_⟩
  intro ε hε p
  by_cases hp : p ∈ K
  · refine (norm_iteratedFDeriv_smul_le ha (hg ε) p (by simp)).trans ?_
    unfold B
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc ((k.choose i:ℝ) * |M i|)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hm i p hp).trans (le_abs_self _))
      (by positivity)) (hb _ ε hε p) (norm_nonneg _) (by positivity)
  · have he : (fun q => a q • g ε q) =ᶠ[𝓝 p] (fun _ => (0:F)) := by
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hp] with q hq
      rw [notMem_support.mp (fun hx => hq (hs ε hε hx)), smul_zero]
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    positivity

end

namespace Prepared

variable {P : Formula F} {f : Slice → F} {L V : ℝ} {K : Set Plane}
    (H : Prepared P f L V K)

def background (p : Point) := H.function (decode L p)

def mask (p : Point) :=
  Lattice.cutoff p.2 * H.system.factor L (p,H.background p)

def forcing (ε : ℝ) (p : Point) := H.mask p • H.correction ε (decode L p)

theorem background_smooth : ContDiff ℝ ∞ H.background :=
  H.approximation.smooth.comp (decode L).contDiff

theorem mask_smooth : ContDiff ℝ ∞ H.mask :=
  (Lattice.cutoff.contDiff.comp contDiff_snd).mul
    ((H.system.factor_smooth L).comp (contDiff_id.prodMk H.background_smooth))

theorem forcing_smooth (ε : ℝ) : ContDiff ℝ ∞ (H.forcing ε) :=
  H.mask_smooth.fun_smul ((H.approximation.regular ε).comp (decode L).contDiff)

theorem forcing_spatial (ε : ℝ) (p : Point) (h : 1/3 ≤ ‖p.2‖) :
    H.forcing ε p = 0 := by
  simp [forcing,mask,Lattice.cutoff_zero h]

theorem forcing_support {ε : ℝ} (hε : 0 < ε) (p : Point)
    (hn : H.forcing ε p ≠ 0) :
    (decode L p).1 ∈ Icc 0 (2*ε) ∧ (decode L p).2.1 ∈ Icc 0 (2*V) := by
  obtain ⟨_,_,hs⟩ := H.approximation.support
  have hh := hs ε hε (show decode L p ∈ Function.support (H.correction ε) from
    fun h => hn (by rw [forcing,h,smul_zero]))
  exact ⟨hh.2.1,hh.2.2.1⟩

theorem forcing_negative {ε : ℝ} (hε : 0 < ε) (p : Point) (hp : p.1 < 0) :
    H.forcing ε p = 0 := by
  by_contra he
  obtain ⟨h₁,h₂⟩ := H.forcing_support hε p he
  rw [decode_apply] at h₁ h₂
  dsimp only at h₁ h₂
  linarith [h₁.1,h₂.1]

theorem rapid (hL : 0 < L) : Rapid H.forcing := by
  have hr : Rapid H.correction := H.approximation.small
  have hs := H.approximation.regular
  obtain ⟨S,hS,hs'⟩ := H.approximation.support
  refine (hr.precomp hs (decode L)).weight
    (fun ε => (hs ε).comp (decode L).contDiff) H.mask_smooth
    (hS.image (encode L).continuous) ?_
  intro ε hε p hp
  exact ⟨decode L p,(hs' ε hε hp).1,encode_decode hL p⟩

theorem small (hL : 0 < L) (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Small 8 (H.forcing ε) a b δ := by
  filter_upwards [small_in_Ck (H.rapid hL) 8 hδ] with ε he
  exact fun k hk p _ => (he k hk p).le

def perturbation := (H.system.normalized L).perturbation H.background

theorem system_local {a b : ℝ} (hab : a < b) : H.perturbation.Local a b 1 := by
  obtain ⟨hB,hC,hR⟩ := (H.system.normalized_regular L).perturbation_smooth H.background_smooth
  refine ⟨hab,zero_lt_one,hB,hC,hR,fun p _ => Operator.perturbation_zero _ _ p,?_,?_⟩
  · intro p _ z _ i j
    have he := section_symmetric L (H.global (decode L p,H.background p + z)).2 i j
    change H.system.factor L (p,H.background p + z) *
      sectionMatrix L (H.system.metric (decode L p,H.background p + z)) i j = _
    rw [he]
    rfl
  · intro p _ z _ w hw
    have he := (H.global (decode L p,H.background p+z)).1.2 w hw
    simp only [perturbation,Operator.perturbation,Principal.normalized,Principal.table,
      Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    simp only [mul_assoc] at he
    exact mul_pos (reciprocal_pos _) he

/-- Finite-time stability now supplies actual smooth wave solutions, with
the same small parameter controlling every point in the compact box. -/
theorem solve [FiniteDimensional ℝ F] (hL : 0 < L) {a b c δ : ℝ}
    (hc : c ∈ Ioo a b) (hc' : c < 0) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ w, H.perturbation.Interior L (H.forcing ε) a b c δ w := by
  obtain ⟨η,hη,h⟩ := H.perturbation.solve_box (H.system_local (hc.1.trans hc.2)) hL hδ
  filter_upwards [self_mem_nhdsWithin,H.small hL a b hη] with ε hε hs
  exact h (H.forcing ε) (H.forcing_smooth ε) (H.forcing_spatial ε) hs c hc
    fun p hp => H.forcing_negative hε p (hp.2.trans_lt hc')

end Prepared

end Chart

end

end NullPenrose.Characteristic.Goursat
