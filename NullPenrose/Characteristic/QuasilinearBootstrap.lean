module

public import NullPenrose.Characteristic.QuasilinearApriori

/-!
# Continuation by a strict bound on the first four spatial derivatives
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

private theorem below_threshold {a s R : ℝ} {q : ℝ → ℝ}
    (h : ContinuousOn q (Icc a s)) (ha : q a < R)
    (hb : ∀ t ∈ Icc a s, (∀ x ∈ Icc a t, q x ≤ R) → q t < R) :
    ∀ t ∈ Icc a s, q t ≤ R := by
  intro t ht
  by_contra! hbad
  let D := {x | x ∈ Icc a s ∧ q x = R}
  have hc : IsCompact D := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq h continuousOn_const) (fun _ hx => hx.1)
  have he : D.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc ht.1
      (h.mono (Icc_subset_Icc_right ht.2)) ⟨ha.le,hbad.le⟩
    exact ⟨x,Icc_subset_Icc_right ht.2 hx,hx'⟩
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn he continuous_id'.continuousOn
  apply hy.2.not_lt
  apply hb y hy.1
  intro z hz
  by_contra! hz'
  have hzs : z ≤ s := hz.2.trans hy.1.2
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hz.1 (h.mono (Icc_subset_Icc_right hzs))
    ⟨ha.le,hz'.le⟩
  have hyx : y ≤ x := hmin (show x ∈ D from ⟨Icc_subset_Icc_right hzs hx,hx'⟩)
  exact hz'.ne (by rw [le_antisymm (hz.2.trans hyx) hx.2,hx'])

universe u

variable {F V : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {A : MatrixField F} {f : Point × F × V → F} {S : Point × F → Bilinear F}
variable {a b ρ δ ε t : ℝ} {v : Point → V}
variable {N : ℕ} [NeZero N]
variable {k : ℕ} {R s : ℝ} {u : Grid N → F} {U : ℝ → Grid N → F}

theorem words_nonempty (k : ℕ) : (words k).Nonempty := ⟨[],by simp⟩

def peak (k : ℕ) (u : Grid N → F) : ℝ :=
  (words k).sup' (words_nonempty k) (fun w => ‖jet w u‖)

theorem peak_le : peak k u ≤ R ↔ SupBound k u R := by
  rw [peak,Finset.sup'_le_iff]
  refine ⟨fun h w hw i => (norm_le_pi_norm _ i).trans (h w ((mem_words _ _).mpr hw)),?_⟩
  intro h w hw
  exact (pi_norm_le_iff_of_nonneg h.nonneg).mpr (h w ((mem_words _ _).mp hw))

@[simp] theorem peak_zero (k : ℕ) : peak k (0 : Grid N → F) = 0 := by
  simp [peak, Finset.sup'_const]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem Evolves.peak_continuous (h : Evolves A f v a s U) (k : ℕ) :
    ContinuousOn (fun t => peak k (U t)) (Icc a s) := by
  refine ContinuousOn.finset_sup'_apply (words_nonempty k) ?_
  intro w _
  exact ContinuousOn.norm fun t ht =>
    ((hasDerivAt_pi.mpr (jet_deriv (h.equation t ht) w)).continuousAt).continuousWithinAt

variable [FiniteDimensional ℝ F]

namespace Control

variable (L : Control A f S a b ρ R 8)

include L

theorem bootstrap (hR : 0 < R) (hρ : R ≤ ρ) (hs : s ∈ Icc a b) (hU : Evolves A f v a s U)
    (hv : ∀ t ∈ Icc a s, SupBound 8 (data N v t) ε)
    (he : ε ≤ R) (hsmall : 8*(L.growth*ε) < R) :
    ∀ t ∈ Icc a s, SupBound 4 (U t) R := by
  have h₀ : peak 4 (U a) < R := by rwa [hU.initial,peak_zero]
  suffices hh : ∀ t ∈ Icc a s, peak 4 (U t) ≤ R from fun t ht => peak_le.mp (hh t ht)
  apply below_threshold (hU.peak_continuous 4) h₀
  intro t ht hlow
  have hl : ∀ z ∈ Icc a t, SupBound 4 (U z) R := fun z hz => peak_le.mp (hlow z hz)
  have hu : ∀ z ∈ Icc a t, ∀ i, ‖U z i‖ ≤ ρ :=
    fun z hz i => (hl z hz [] (Nat.zero_le _) i).trans hρ
  have hp := L.pointwise (Icc_subset_Icc_right hs.2 ht) (hU.restrict ht.2) hu hl
    (fun z hz => hv z (Icc_subset_Icc_right ht.2 hz)) he
  exact (peak_le.mpr (hp.weaken (by decide : 4 ≤ 8-3) le_rfl)).trans_lt hsmall

omit [FiniteDimensional ℝ F] in
theorem threshold (hR : 0 < R) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ 8*(L.growth*ε) < R ∧ 8*(L.growth*ε) ≤ δ ∧
      4*L.C*(8*(L.growth*ε)+ε) ≤ δ := by
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < R := nhdsWithin_le_nhds (gt_mem_nhds hR)
  have h₂ : ∀ᶠ ε in 𝓝[>] (0:ℝ), 8*(L.growth*ε) < min R δ :=
    (continuous_const.mul (continuous_const.mul continuous_id')).continuousWithinAt
      (gt_mem_nhds (by simp [hR,hδ]))
  have h₃ : ∀ᶠ ε in 𝓝[>] (0:ℝ), 4*L.C*(8*(L.growth*ε)+ε) < δ :=
    (continuous_const.mul ((continuous_const.mul
      (continuous_const.mul continuous_id')).add continuous_id')).continuousWithinAt
      (gt_mem_nhds (by simp [hδ]))
  have h₀ : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,h,h',h''⟩ := (h₀.and (h₁.and (h₂.and h₃))).exists
  exact ⟨ε,hε,h.le,(lt_min_iff.mp h').1,(lt_min_iff.mp h').2.le,h''.le⟩

theorem vanishing (hs : s ∈ Icc a b) (hU : Evolves A f v a s U)
    (hu : ∀ t ∈ Icc a s, ∀ i, ‖U t i‖ ≤ ρ)
    (hl : ∀ t ∈ Icc a s, SupBound 4 (U t) R)
    (hv : ∀ p : Point, p.1 ∈ Icc a s → v p = 0) : U s = 0 := by
  have hd (t) (ht : t ∈ Icc a s) : SupBound 8 (data N v t) 0 := by
    have he : data N v t = 0 := funext fun i => hv (t,gridPoint i) ht
    rw [he]
    intro w _ i
    simp
  have hp := L.pointwise hs hU hu hl hd L.bound
  funext i
  have hi := hp [] (Nat.zero_le _) i
  simpa using hi

end Control

end NullPenrose.Characteristic.Quasilinear
