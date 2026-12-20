module

public import NullPenrose.Restart.CornerFinite

/-!
# Exact cancellation of the prescribed source on a finite slab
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

namespace Prepared

variable {P : Formula F} {f : Slice → F} {L V : ℝ} {K : Set Plane}
    (H : Prepared P f L V K)

def actual (w : Point → F) : Slice → F := (H.background + w) ∘ encode L

theorem background_eq (hL : 0 < L) :
    H.background ∘ encode L = H.function := by
  funext p
  rw [Function.comp_apply,background,decode_encode hL]

theorem actual_eq (hL : 0 < L) (w : Point → F) (p : Slice) :
    H.actual w p = H.function p + w (encode L p) := by
  simp only [actual,Function.comp_apply,Pi.add_apply,background,decode_encode hL]

theorem op_normalized (hL : 0 < L) {p : Point} {u : Point → F}
    (hu : ContDiffAt ℝ ∞ u p) :
    (H.system.normalized L).op u p = -(H.system.factor L (p,u p) •
      H.system.op (u ∘ encode L) (decode L p)) :=
  H.system.normalized_op hL hu
    (Ioo_subset_Icc_self (H.global (decode L p,u p)).1.1)

theorem background_cancel (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) (ht : ε ≤ 1)
    {p : Point} (hp : decode L p ∈ slab ε V K) (hx : ‖p.2‖ ≤ 1/4) :
    (H.system.normalized L).op H.background p + H.forcing ε p = 0 := by
  have hs := H.approximation.vanish ε hε ht hp
  change H.system.reduced.op H.function (decode L p) - H.correction ε (decode L p) = 0 at hs
  rw [H.system.op_eq H.approximation.smooth] at hs
  rw [H.op_normalized hL H.background_smooth.contDiffAt,H.background_eq hL,sub_eq_zero.mp hs,
    forcing,mask,Lattice.cutoff_one hx,one_mul,neg_add_cancel]

variable {H} {a b c δ ε : ℝ} {w : Point → F}

theorem residual_identity
    (hw : H.perturbation.Interior L (H.forcing ε) a b c δ w)
    {p : Point} (hp : p ∈ region a b) (hx : ‖p.2‖ ≤ 1/4) :
    (H.system.normalized L).op (H.background + w) p =
      (H.system.normalized L).op H.background p + H.forcing ε p :=
  ((H.system.normalized L).perturbation_iff H.background_smooth.contDiffAt
    (hw.smooth p hp) (H.forcing ε p)).mp (hw.equation p hp hx)

theorem system_exact (hL : 0 < L) (hε : 0 < ε) (ht : ε ≤ 1)
    (hw : H.perturbation.Interior L (H.forcing ε) a b c δ w)
    {p : Point} (hp : p ∈ region a b) (hx : ‖p.2‖ ≤ 1/4) (hz : decode L p ∈ slab ε V K) :
    H.system.op (H.actual w) (decode L p) = 0 := by
  have he := residual_identity hw hp hx
  rw [H.background_cancel hL hε ht hz hx,
    H.op_normalized hL (u := H.background + w) (H.background_smooth.contDiffAt.add (hw.smooth p hp)),neg_eq_zero,
    smul_eq_zero] at he
  exact he.resolve_left (ne_of_gt (reciprocal_pos _))

theorem physical (hL : 0 < L) (hε : 0 < ε) (ht : ε ≤ 1)
    (hδ : δ ≤ H.radius) (hr : ε ≤ H.radius)
    (hw : H.perturbation.Interior L (H.forcing ε) a b c δ w)
    {p : Slice} (hp : p ∈ slab ε V K) (hs : encode L p ∈ region a b)
    (hx : ‖(encode L p).2‖ ≤ 1/4) :
    ContDiffAt ℝ ∞ (H.actual w) p ∧ ‖H.actual w p - H.function p‖ ≤ δ ∧
      (p,H.actual w p) ∈ P.domain ∧ P.op (H.actual w) p = 0 := by
  have hu := H.background_smooth.contDiffAt.add (hw.smooth _ hs)
  have he : ‖H.actual w p - H.function p‖ ≤ δ := by
    rw [H.actual_eq hL, add_sub_cancel_left]
    exact (norm_fst_le (firstJet w (encode L p))).trans (hw.small _ hs)
  have hp' : p ∈ slab H.radius V K := ⟨⟨hp.1.1,hp.1.2.trans hr⟩,hp.2⟩
  have ha := H.agrees p hp' (H.actual w) (he.trans hδ)
  refine ⟨hu.comp p (encode L).contDiff.contDiffAt, he, ha.1, ?_⟩
  rw [← ha.2]
  simpa only [decode_encode hL] using
    system_exact hL hε ht hw hs hx (by rwa [decode_encode hL])

end Prepared

structure Size (K : Set Plane) (V L : ℝ) : Prop where
  positive : 0 < L
  time : 4*(V+1) ≤ L
  spatial : ∀ x ∈ K, 4*‖x‖ ≤ L

theorem size_exists {K : Set Plane} (hK : IsCompact K) (V : ℝ) : ∃ L, Size K V L := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  refine ⟨max 1 (max (4*(V+1)) (4*M)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),fun x hx => ?_⟩
  change 4 * ‖id x‖ ≤ _
  exact (mul_le_mul_of_nonneg_left (hM x hx) (by norm_num : (0:ℝ) ≤ 4)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

theorem Size.encoded {K : Set Plane} {V L ε : ℝ} (h : Size K V L) (hε : ε < 1)
    {p : Slice} (hp : p ∈ slab ε V K) :
    encode L p ∈ region (-1) (V+1) ∧ ‖(encode L p).2‖ ≤ 1/4 := by
  have hu := hp.1
  have hv := hp.2.1
  have hx := h.spatial _ hp.2.2
  rw [encode_apply]
  refine ⟨⟨?_,mem_univ _⟩,?_⟩
  · exact ⟨by dsimp only; linarith [hu.1,hv.1],by dsimp only; linarith [hu.2,hv.2]⟩
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  intro i
  have hL := h.positive
  have hx' (j : Fin 2) : 4 * |p.2.2 j| ≤ L :=
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm p.2.2 j) (by norm_num : (0:ℝ) ≤ 4)).trans hx
  fin_cases i <;> simp [abs_of_pos hL] <;> rw [div_le_iff₀ hL]
  · have h₀ := h.time
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  · linarith [hx' 0]
  · linarith [hx' 1]

/-- The hyperbolic Cauchy solve produces exact solutions of the original
unforced equation on a positive-thickness one-sided neighborhood, uniformly
over the given compact angular patch. Initial data identification is a
separate domain-of-dependence step. -/
theorem finite_slab [FiniteDimensional ℝ F] (P : Formula F)
    {f : Slice → F} {K : Set Plane} {Z : Set Slice} {V δ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hV : 0 < V) (hδ : 0 < δ) (ho : IsOpen Z) (h : P.Initial f Z)
    (hk : IsCompact K) (ha : longLeg V K ⊆ Z) :
    ∃ L : ℝ, ∃ H : Prepared P f L V K, Size K V L ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ u : Slice → F, ∀ p ∈ slab ε V K,
        ContDiffAt ℝ ∞ u p ∧ ‖u p - H.function p‖ ≤ δ ∧
          (p,u p) ∈ P.domain ∧ P.op u p = 0 := by
  obtain ⟨L,hL⟩ := size_exists hk V
  obtain ⟨H⟩ := prepared P hL.positive hV hf ho h hk ha
  refine ⟨L,H,hL,?_⟩
  have hc : -(1/2:ℝ) ∈ Ioo (-1) (V+1) := ⟨by norm_num,by linarith⟩
  have hs := H.solve hL.positive hc (by norm_num) (lt_min hδ H.positive)
  filter_upwards [hs,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds H.positive)] with ε he hε ht hr
  obtain ⟨w,hw⟩ := he
  refine ⟨H.actual w,?_⟩
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := hL.encoded ht hp
  obtain ⟨h₁,h₂,h₃⟩ := Prepared.physical hL.positive hε (le_of_lt ht)
    (min_le_right δ H.radius) (le_of_lt hr) hw hp hp₁ hp₂
  exact ⟨h₁,h₂.trans (min_le_left _ _),h₃⟩

end Chart

end

end NullPenrose.Characteristic.Goursat
