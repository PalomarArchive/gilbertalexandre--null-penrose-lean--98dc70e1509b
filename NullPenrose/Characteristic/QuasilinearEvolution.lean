module

public import NullPenrose.Characteristic.QuasilinearBootstrap
public import NullPenrose.Characteristic.QuasilinearContinuation

/-!
# Uniform existence and propagation of arbitrarily high regularity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

universe u

variable {F V : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {A : MatrixField F} {f : Point × F × V → F} {S : Point × F → Bilinear F}
variable {a b ρ δ ε t : ℝ} {v : Point → V}
variable {N : ℕ} [NeZero N]

theorem Coefficients.smooth_rhs (h : Coefficients A f v) :
    ContDiff ℝ 1 (Function.uncurry (rhs (N := N) A f v)) := by
  have hi (i : Grid N) : ContDiff ℝ 1 (fun x : ℝ × (Grid N → F) => x.2 i) := by
    fun_prop
  have hc (i : Grid N) (j : Axis) : ContDiff ℝ 1 (fun x : ℝ × (Grid N → F) => central j x.2 i) := by
    unfold central diff
    fun_prop
  have hp (i : Grid N) : ContDiff ℝ 1 (fun x : ℝ × (Grid N → F) => (x.1,gridPoint i)) :=
    contDiff_fst.prodMk contDiff_const
  apply contDiff_pi.mpr
  intro i
  refine ContDiff.add (ContDiff.sum fun j _ =>
    (((h.matrix j).of_le (by simp)).comp ((hp i).prodMk (hi i))).clm_apply (hc i j)) ?_
  exact (h.source.of_le (by simp)).comp ((hp i).prodMk
    ((hi i).prodMk ((h.forcing.of_le (by simp)).comp (hp i))))

variable [FiniteDimensional ℝ F]

theorem Control.grid_exists {R : ℝ} (L : Control A f S a b ρ R 8) (hR : 0 < R) (hρ : R ≤ ρ)
    (hc : Coefficients A f v) (he : ε ≤ R) (hsmall : 8*(L.growth*ε) < R)
    (hv : ∀ t ∈ Icc a b, SupBound 8 (data N v t) ε) :
    ∃ U : ℝ → Grid N → F, Evolves A f v a b U ∧
      ∀ t ∈ Icc a b, SupBound 4 (U t) R := by
  have hb : ∀ s ∈ Icc a b, ∀ U : ℝ → Grid N → F, Evolves A f v a s U →
      ∀ t ∈ Icc a s, SupBound 4 (U t) R :=
    fun _ hs _ hu => L.bootstrap hR hρ hs hu
      (fun t ht => hv t (Icc_subset_Icc_right hs.2 ht)) he hsmall
  have hB : ∀ s ∈ Icc a b, ∀ U : ℝ → Grid N → F, Evolves A f v a s U → ‖U s‖ ≤ R :=
    fun s hs U hU => (pi_norm_le_iff_of_nonneg hR.le).mpr
      (hb s hs U hU s (right_mem_Icc.mpr hs.1) [] (Nat.zero_le _))
  obtain ⟨U,hzero,hU⟩ := continuation hc.smooth_rhs L.system.time hR
    (fun s hs U hi hd => hB s hs U ⟨hi,hd⟩)
  exact ⟨U,⟨hzero,hU⟩,hb b (right_mem_Icc.mpr L.system.time.le) U ⟨hzero,hU⟩⟩

variable [FiniteDimensional ℝ V]
variable {U : ∀ (N : ℕ) [NeZero N], ℝ → Grid N → F}
variable {R : ℝ}

theorem System.higher (h : System A f S a b ρ) (hv : Coefficients A f v)
    (hR : 0 < R) (hρ : R ≤ ρ) (hU : ∀ (N : ℕ) [NeZero N], Evolves A f v a b (U N))
    (hlow : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, SupBound 4 (U N t) R) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, SupBound (k+4) (U N t) B := by
  induction k with
  | zero => exact ⟨R,hR,hlow⟩
  | succ k ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨D,hD,hd⟩ := sampled_bound hv.forcing hv.forcing_period a b (k+8)
    obtain ⟨L⟩ := h.control (show 8 ≤ k+8 by omega) (show 0 ≤ max B D from
      hB.le.trans (le_max_left _ _))
    refine ⟨8*(L.growth*D),mul_pos (by norm_num) (mul_pos L.growth_pos hD),?_⟩
    intro N _ t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hu (s) (hs : s ∈ Icc a t) (i) : ‖U N s i‖ ≤ ρ :=
      (hlow N s (hsub hs) [] (Nat.zero_le _) i).trans hρ
    have hl (s) (hs : s ∈ Icc a t) : SupBound (k+8-4) (U N s) (max B D) :=
      (hb N s (hsub hs)).weaken (by omega) (le_max_left _ _)
    exact (L.pointwise ht ((hU N).restrict ht.2) hu hl
      (fun s hs => hd N s (hsub hs)) (le_max_right _ _)).weaken (by omega) le_rfl

theorem System.all_jets (h : System A f S a b ρ) (hv : Coefficients A f v)
    (hR : 0 < R) (hρ : R ≤ ρ) (hU : ∀ (N : ℕ) [NeZero N], Evolves A f v a b (U N))
    (hlow : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, SupBound 4 (U N t) R) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b,
      ∀ w : List Axis, w.length ≤ k → ∀ i,
        ‖jet w (U N t) i‖ ≤ B ∧ ‖jet w (rhs A f v t (U N t)) i‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := h.higher hv hR hρ hU hlow k
  obtain ⟨D,_,hd⟩ := sampled_bound hv.forcing hv.forcing_period a b k
  obtain ⟨C,_,hc⟩ := h.rhs_sup k (max B D) (hB.le.trans (le_max_left _ _))
  refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
  intro N _ t ht w hw i
  have hu := hb N t ht
  have hv' := (hd N t ht).weaken le_rfl (le_max_right B D)
  have hh := hc N t ht _ v (hu.weaken (by omega) (le_max_left _ _)) hv'
  exact ⟨(hu w (by omega) i).trans (le_max_left _ _),(hh w hw i).trans (le_max_right _ _)⟩

end NullPenrose.Characteristic.Quasilinear
