module

public import NullPenrose.Degree.Continuation

/-!
# The convex domain `𝒪_*` of `thm:fit` and the Leray–Schauder step

In the proof of Theorem 12 (`thm:fit`) the fixed-point problem lives in `𝒳₀ = ℝ × C⁰(T^*𝕊²)`
on the bounded open set
`𝒪_* = {(a, b) : ū/2 < a < 2A_*, Δ_c(a, |b|) > δ_*/2 on the whole sky}`.
Since `d_c(a) = (3√3/2) a` is linear in `a`, the gap condition is the cone condition
`max |b| < κ a` with `κ = √(1 - δ_*/2) · 3√3/2`, which is convex in `(a, b)`.

* `Ostar ub A κ`: the set `{(a, b) : ub/2 < a < 2A, ‖b‖ < κ a}` in `ℝ × F` for any real normed
  space `F` (in the application `F` is a space of continuous fields with the sup norm, so
  `‖b‖ = max |b|`). It is open (`isOpen_Ostar`), bounded (`isBounded_Ostar`), convex
  (`convex_Ostar`) and contains the round seed `(ub, 0)` (`seed_mem_Ostar`). Its closure lies in
  the closed version `OstarLe` (`closure_Ostar_subset`) and on its frontier one of the three
  inequalities is an equality (`mem_frontier_Ostar`).
* `exists_fixedPoint_of_apriori`: **the Leray–Schauder step of `thm:fit`**. If `H` is a compact
  homotopy on `closure 𝒪_*`, every fixed point of every `H t` in `closure 𝒪_*` obeys the a priori
  confinement `ub ≤ a ≤ A`, `‖b‖ ≤ κ_* a` with `κ_* < κ` (the output of `lem:apriori`), and
  `(ub, 0)` is the unique fixed point of `H 0` in `𝒪_*` with `D(Id - H 0)(ub, 0) = Id`
  (`lem:degree`), then `H 1` has a fixed point in `𝒪_*`. The frontier condition of
  `Degree.leraySchauder_continuation_of_convex` is discharged from the confinement.
* `toyHom_exists_fixedPoint`: a compiled witness in `F = ℝ` with a non-constant, nonlinear
  `H 1` that is not `1`-Lipschitz.
-/

@[expose] public section

namespace NullPenrose.Fit

noncomputable section

open Set Metric Filter Topology Function

variable {F : Type*} [NormedAddCommGroup F]

/-- **The domain `𝒪_*`**: `ub/2 < a < 2A` and `‖b‖ < κ a`. -/
def Ostar (ub A κ : ℝ) : Set (ℝ × F) := {p | ub / 2 < p.1 ∧ p.1 < 2 * A ∧ ‖p.2‖ < κ * p.1}

/-- The closed version `ub/2 ≤ a ≤ 2A`, `‖b‖ ≤ κ a`. -/
def OstarLe (ub A κ : ℝ) : Set (ℝ × F) := {p | ub / 2 ≤ p.1 ∧ p.1 ≤ 2 * A ∧ ‖p.2‖ ≤ κ * p.1}

variable {ub A κ : ℝ}

lemma mem_Ostar {p : ℝ × F} : p ∈ Ostar ub A κ ↔ ub / 2 < p.1 ∧ p.1 < 2 * A ∧ ‖p.2‖ < κ * p.1 :=
  Iff.rfl

lemma mem_OstarLe {p : ℝ × F} :
    p ∈ OstarLe ub A κ ↔ ub / 2 ≤ p.1 ∧ p.1 ≤ 2 * A ∧ ‖p.2‖ ≤ κ * p.1 := Iff.rfl

theorem isOpen_Ostar : IsOpen (Ostar ub A κ : Set (ℝ × F)) := by
  have h1 : IsOpen {p : ℝ × F | ub / 2 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × F | p.1 < 2 * A} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {p : ℝ × F | ‖p.2‖ < κ * p.1} :=
    isOpen_lt continuous_snd.norm (continuous_const.mul continuous_fst)
  exact h1.inter (h2.inter h3)

theorem isClosed_OstarLe : IsClosed (OstarLe ub A κ : Set (ℝ × F)) := by
  have h1 : IsClosed {p : ℝ × F | ub / 2 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × F | p.1 ≤ 2 * A} := isClosed_le continuous_fst continuous_const
  have h3 : IsClosed {p : ℝ × F | ‖p.2‖ ≤ κ * p.1} :=
    isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst)
  exact h1.inter (h2.inter h3)

lemma Ostar_subset_OstarLe : (Ostar ub A κ : Set (ℝ × F)) ⊆ OstarLe ub A κ :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

theorem closure_Ostar_subset : closure (Ostar ub A κ : Set (ℝ × F)) ⊆ OstarLe ub A κ :=
  closure_minimal Ostar_subset_OstarLe isClosed_OstarLe

variable [NormedSpace ℝ F] in
/-- **`𝒪_*` is convex**: `‖b‖ - κ a` is a convex function. -/
theorem convex_Ostar : Convex ℝ (Ostar ub A κ : Set (ℝ × F)) := by
  intro p hp q hq s t hs ht hst
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  simp only [Ostar, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · have : ub / 2 = s * (ub / 2) + t * (ub / 2) := by rw [← add_mul, hst, one_mul]
    rw [this]
    rcases hs.lt_or_eq with hs' | hs'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp1 hs')
        (mul_le_mul_of_nonneg_left hq1.le ht)
    · rw [← hs'] at hst ⊢
      rw [zero_add] at hst
      rw [hst]; simp [hq1]
  · have : 2 * A = s * (2 * A) + t * (2 * A) := by rw [← add_mul, hst, one_mul]
    rw [this]
    rcases hs.lt_or_eq with hs' | hs'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp2 hs')
        (mul_le_mul_of_nonneg_left hq2.le ht)
    · rw [← hs'] at hst ⊢
      rw [zero_add] at hst
      rw [hst]; simp [hq2]
  · calc ‖s • p.2 + t • q.2‖ ≤ ‖s • p.2‖ + ‖t • q.2‖ := norm_add_le _ _
      _ = s * ‖p.2‖ + t * ‖q.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      _ < κ * (s * p.1 + t * q.1) := by
          rcases hs.lt_or_eq with hs' | hs'
          · have := mul_lt_mul_of_pos_left hp3 hs'
            have := mul_le_mul_of_nonneg_left hq3.le ht
            nlinarith
          · rw [← hs'] at hst ⊢
            rw [zero_add] at hst
            rw [hst]; simpa using hq3

/-- **`𝒪_*` is bounded.** -/
theorem isBounded_Ostar : Bornology.IsBounded (Ostar ub A κ : Set (ℝ × F)) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨|ub / 2| + |2 * A| + |κ| * (|ub / 2| + |2 * A|), fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hp
  have ha : |p.1| ≤ |ub / 2| + |2 * A| := by
    rw [abs_le]; constructor <;>
      linarith [neg_abs_le (ub / 2), le_abs_self (2 * A), abs_nonneg (ub / 2),
        abs_nonneg (2 * A)]
  have hb : ‖p.2‖ ≤ |κ| * (|ub / 2| + |2 * A|) :=
    calc ‖p.2‖ ≤ κ * p.1 := h3.le
      _ ≤ |κ * p.1| := le_abs_self _
      _ = |κ| * |p.1| := abs_mul _ _
      _ ≤ |κ| * (|ub / 2| + |2 * A|) := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  constructor
  · nlinarith [abs_nonneg κ, abs_nonneg (ub / 2), abs_nonneg (2 * A)]
  · nlinarith [abs_nonneg (ub / 2), abs_nonneg (2 * A)]

/-- The round seed `(ub, 0)` lies in `𝒪_*`. -/
theorem seed_mem_Ostar (hub : 0 < ub) (hA : ub ≤ A) (hκ : 0 < κ) :
    ((ub, 0) : ℝ × F) ∈ Ostar ub A κ :=
  ⟨by linarith, by linarith, by simpa using mul_pos hκ hub⟩

/-- On the frontier of `𝒪_*` one of the three inequalities is an equality. -/
theorem mem_frontier_Ostar {p : ℝ × F} (hp : p ∈ frontier (Ostar ub A κ)) :
    p ∈ OstarLe ub A κ ∧ (p.1 = ub / 2 ∨ p.1 = 2 * A ∨ ‖p.2‖ = κ * p.1) := by
  have hcl : p ∈ OstarLe ub A κ := closure_Ostar_subset (frontier_subset_closure hp)
  refine ⟨hcl, ?_⟩
  have hnot : p ∉ Ostar ub A κ := by
    intro h
    rw [isOpen_Ostar.frontier_eq] at hp
    exact hp.2 h
  obtain ⟨h1, h2, h3⟩ := hcl
  by_contra hne
  push Not at hne
  exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2.1,
    lt_of_le_of_ne h3 hne.2.2⟩

/-- **The Leray–Schauder step of `thm:fit`.** Let `H` be a compact homotopy on `closure 𝒪_*`.
If every fixed point `(a, b)` of every `H t` in `closure 𝒪_*` satisfies the a priori confinement
`ub ≤ a ≤ A`, `‖b‖ ≤ κ_* a` with `0 ≤ κ_* < κ` (`lem:apriori`), and `(ub, 0)` is the unique fixed
point of `H 0` in `𝒪_*` with `D(Id - H 0)(ub, 0) = Id` (`lem:degree`), then `H 1` has a fixed
point in `𝒪_*`. -/
theorem exists_fixedPoint_of_apriori [NormedSpace ℝ F] [CompleteSpace F] {κs : ℝ} (hub : 0 < ub) (hA : ub ≤ A)
    (hκs : 0 ≤ κs) (hκ : κs < κ) {H : ℝ → ℝ × F → ℝ × F}
    (hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ closure (Ostar ub A κ)))
    (hHK : ∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (closure (Ostar ub A κ)) K)
    (hapriori : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closure (Ostar ub A κ), H t p = p →
      ub ≤ p.1 ∧ p.1 ≤ A ∧ ‖p.2‖ ≤ κs * p.1)
    (hfix : H 0 (ub, 0) = (ub, 0))
    (huniq : ∀ p ∈ Ostar ub A κ, H 0 p = p → p = (ub, 0))
    (hderiv : HasFDerivAt (fun p => p - H 0 p) (ContinuousLinearMap.id ℝ (ℝ × F)) (ub, 0)) :
    ∃ p ∈ Ostar ub A κ, H 1 p = p := by
  have hκ0 : 0 < κ := lt_of_le_of_lt hκs hκ
  refine Degree.leraySchauder_continuation_of_convex isOpen_Ostar isBounded_Ostar convex_Ostar
    (seed_mem_Ostar hub hA hκ0) hH hHK ?_ hfix huniq hderiv
  intro t ht p hp hHp
  obtain ⟨-, hcase⟩ := mem_frontier_Ostar hp
  obtain ⟨h1, h2, h3⟩ := hapriori t ht p (frontier_subset_closure hp) hHp
  rcases hcase with he | he | he
  · linarith
  · linarith
  · have hpa : 0 < p.1 := by linarith
    have : κs * p.1 < κ * p.1 := mul_lt_mul_of_pos_right hκ hpa
    linarith

/-! ## A compiled witness with a non-constant, nonlinear `H 1` -/

/-- `H_t(a, b) = (ub + t (ub/8)(1 + cos b), t (ub/8) sin a)` on `ℝ × ℝ`. -/
def toyHom (ub t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (ub + t * (ub / 8) * (1 + Real.cos p.2), t * (ub / 8) * Real.sin p.1)

lemma continuous_toyHom (ub : ℝ) : Continuous (uncurry (toyHom ub)) := by
  unfold toyHom; fun_prop

/-- `toyHom ub 1` is not constant. -/
theorem toyHom_one_ne (hub : 0 < ub) : toyHom ub 1 (0, 0) ≠ toyHom ub 1 (Real.pi / 2, 0) := by
  intro h
  have := congrArg Prod.snd h
  simp only [toyHom, Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one, one_mul] at this
  linarith

/-- **The witness**: `exists_fixedPoint_of_apriori` applies to `toyHom` on `𝒪_*` with
`A = 2ub`, `κ = 1/4`, `κ_* = 1/8`, and gives a solution of
`a = ub + (ub/8)(1 + cos b)`, `b = (ub/8) sin a` in `𝒪_*`. -/
theorem toyHom_exists_fixedPoint (hub : 0 < ub) :
    ∃ p ∈ (Ostar ub (2 * ub) (1 / 4) : Set (ℝ × ℝ)), toyHom ub 1 p = p := by
  have hcl := closure_Ostar_subset (ub := ub) (A := 2 * ub) (κ := (1 / 4 : ℝ)) (F := ℝ)
  have hb8 : 0 < ub / 8 := by positivity
  -- the compact image box
  set K : Set (ℝ × ℝ) := Icc ub (ub + ub / 4) ×ˢ Icc (-(ub / 8)) (ub / 8)
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, toyHom ub t p ∈ K := by
    intro t ht p
    have hc1 := Real.neg_one_le_cos p.2
    have hc2 := Real.cos_le_one p.2
    have hs1 := Real.neg_one_le_sin p.1
    have hs2 := Real.sin_le_one p.1
    have ht0 := ht.1
    have ht1 := ht.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show ub ≤ ub + t * (ub / 8) * (1 + Real.cos p.2)
      have : 0 ≤ t * (ub / 8) * (1 + Real.cos p.2) := by
        apply mul_nonneg (mul_nonneg ht0 hb8.le); linarith
      linarith
    · show ub + t * (ub / 8) * (1 + Real.cos p.2) ≤ ub + ub / 4
      have : t * (ub / 8) * (1 + Real.cos p.2) ≤ 1 * (ub / 8) * 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right ht1 hb8.le) (by linarith) (by linarith)
          (by positivity)
      linarith
    · show -(ub / 8) ≤ t * (ub / 8) * Real.sin p.1
      have : -(t * (ub / 8)) ≤ t * (ub / 8) * Real.sin p.1 := by
        nlinarith [mul_nonneg ht0 hb8.le]
      nlinarith [mul_le_mul_of_nonneg_right ht1 hb8.le]
    · show t * (ub / 8) * Real.sin p.1 ≤ ub / 8
      have : t * (ub / 8) * Real.sin p.1 ≤ t * (ub / 8) := by
        nlinarith [mul_nonneg ht0 hb8.le]
      nlinarith [mul_le_mul_of_nonneg_right ht1 hb8.le]
  have hderiv : HasFDerivAt (fun p => p - toyHom ub 0 p) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (ub, 0) := by
    have e : (fun p => p - toyHom ub 0 p) = fun p => p - (ub, 0) := by
      funext p; simp [toyHom]
    rw [e]
    exact (hasFDerivAt_id _).sub_const _
  refine exists_fixedPoint_of_apriori (κs := 1 / 8) hub (by linarith) (by norm_num) (by norm_num)
    (continuous_toyHom ub).continuousOn
    ⟨K, isCompact_Icc.prod isCompact_Icc, fun t ht p _ => hbox t ht p⟩ ?_ ?_ ?_ hderiv
  · intro t ht p _ hp
    have hK := hbox t ht p
    rw [hp] at hK
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hK
    refine ⟨h1, by linarith, ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  · simp [toyHom]
  · intro p _ hp
    rw [← hp]; simp [toyHom]

end

end NullPenrose.Fit
