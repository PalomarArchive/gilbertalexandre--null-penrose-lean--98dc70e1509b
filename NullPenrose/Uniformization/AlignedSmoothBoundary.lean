module

public import NullPenrose.Uniformization.AlignedBoundary

/-!
# Higher-order alignment at a conformally compact end

The radial extension of an angular coefficient is smooth in a collar
of the boundary sphere. Its angular derivatives are therefore new
coefficients of the same kind. Induction yields common component
bounds to every prescribed finite order and hence angular
diffeomorphisms with one additional derivative.
-/

@[expose] public section

set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization

noncomputable section

open Filter Topology Set
open NullPenrose.SphereGreenOperator NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.Potential
open NullPenrose.Potential.Schauder CK Sky GeometricPullback Angular
open scoped ContDiff

namespace Classic

variable {a : Exponent} {k : ℕ} {r s : ℝ} {f : Sph → ℝ}

lemma mono (h : Classic a k r f) (hrs : r ≤ s) : Classic a k s f := by
  induction k generalizing f with
  | zero =>
    rw [Classic] at *
    exact ⟨fun x => (h.1 x).trans hrs, fun x y =>
      (h.2 x y).trans (mul_le_mul_of_nonneg_right hrs (by positivity))⟩
  | succ k ih =>
    rw [Classic] at h ⊢
    exact ⟨ih h.1, h.2.1, fun i => ih (h.2.2 i)⟩

lemma lower {j : ℕ} (h : Classic a k r f) (hj : j ≤ k) : Classic a j r f := by
  induction hj with
  | refl => exact h
  | step _ ih =>
    rw [Classic] at h
    exact ih h.1

lemma scale (h : Classic a k r f) {c : ℝ} (hc : 0 ≤ c) :
    Classic a k (c * r) (fun x => c * f x) := by
  induction k generalizing f with
  | zero =>
    rw [Classic] at h ⊢
    constructor
    · intro x
      rw [norm_mul, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (h.1 x) hc
    · intro x y
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.2 x y) hc
  | succ k ih =>
    rw [Classic] at h ⊢
    refine ⟨ih h.1, contDiffOn_const.mul h.2.1, fun i => ?_⟩
    have he (x : Sph) : partialD (fun y => c * f y) i x = c * partialD f i x := by
      have hd := (h.2.1.contDiffAt (isOpen_ne_zero.mem_nhds (sph_ne_zero x))).differentiableAt
        one_ne_zero
      change fderiv ℝ (c • extend f) x (axis i) = _
      rw [fderiv_const_smul hd]
      rfl
    rw [funext he]
    exact ih (h.2.2 i)

lemma uniform {ι : Type*} [Finite ι] {u : ι → ℝ → Sph → ℝ}
    (h : ∀ i, ∃ B > 0, ∀ᶠ z in 𝓝[>] (0:ℝ), Classic a k B (u i z)) :
    ∃ B > 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ i, Classic a k B (u i z) := by
  choose C _ hC using h
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨max B 1, lt_max_of_lt_right zero_lt_one, eventually_all.mpr fun i => ?_⟩
  exact (hC i).mono fun _ hz => hz.mono ((hB (mem_range_self i)).trans (le_max_left _ _))

end Classic

namespace AdS

/-- The first angular derivatives are themselves collar coefficients. -/
def angularD (A : ℝ × Fit.E3 → ℝ) (i : Fin 3) (p : ℝ × Fit.E3) : ℝ :=
  fderiv ℝ (extend fun x => A (p.1,x)) p.2 (axis i)

lemma angularD_smooth {A : ℝ × Fit.E3 → ℝ}
    (hA : ∀ x : Sph, ContDiffAt ℝ ∞ A (0, (x:Fit.E3))) (i : Fin 3) (x : Sph) :
    ContDiffAt ℝ ∞ (angularD A i) (0, (x:Fit.E3)) := by
  let X := ((0:ℝ), (x:Fit.E3))
  let G (p : ℝ × Fit.E3) := extend fun y => A (p.1, y)
  have h : ContDiffAt ℝ ∞ (Function.uncurry G) (X, X.2) := by
    have hn : ContDiffAt ℝ ∞ nrmE X.2 := contDiffAt_nrmE (sph_ne_zero x)
    have hp : ContDiffAt ℝ ∞ (fun t : (ℝ × Fit.E3) × Fit.E3 => (t.1.1, nrmE t.2)) (X, X.2) :=
      contDiffAt_fst.fst.prodMk (hn.comp (f := Prod.snd) (X, X.2) contDiffAt_snd)
    have h' : ContDiffAt ℝ ∞ A (X.1, nrmE X.2) := by
      rw [show nrmE X.2 = (x:Fit.E3) from nrmE_sph x]
      exact hA x
    refine (h'.comp (X, X.2) hp).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (isOpen_ne_zero.mem_nhds (show (X,X.2).2 ≠ 0 from sph_ne_zero x))] with t ht
    change A (t.1.1, (radE t.2 : Fit.E3)) = A (t.1.1, nrmE t.2)
    rw [radE_coe ht]
  have hd : ContDiffAt ℝ ∞ (fun p => fderiv ℝ (G p) p.2) X :=
    h.fderiv contDiffAt_snd (by simp)
  exact hd.clm_apply contDiffAt_const

lemma extend_smooth {A : ℝ × Fit.E3 → ℝ} {z : ℝ}
    (hA : ∀ x : Sph, ContDiffAt ℝ 1 A (z, (x:Fit.E3))) :
    ContDiffOn ℝ 1 (extend fun x => A (z,x)) {p | p ≠ 0} := by
  intro p hp
  have hn : ContDiffAt ℝ 1 nrmE p := contDiffAt_nrmE hp
  have ha := hA (radE p)
  rw [radE_coe hp] at ha
  refine ((ha.comp p (contDiffAt_const.prodMk hn)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [isOpen_ne_zero.mem_nhds hp] with u hu
  change A (z, (radE u : Fit.E3)) = A (z, nrmE u)
  rw [radE_coe hu]

/-- Uniform angular bounds to any given order. -/
theorem coefficient_classic (a : Exponent) (k : ℕ) {A : ℝ × Fit.E3 → ℝ}
    (hA : ∀ x : Sph, ContDiffAt ℝ ∞ A (0, (x:Fit.E3))) :
    ∃ B > 0, ∀ᶠ z in 𝓝[>] (0:ℝ), Classic a k B (fun x => A (z,x)) := by
  have h₁ (x : Sph) : ContDiffAt ℝ 1 A (0, (x:Fit.E3)) := (hA x).of_le (by simp)
  induction k generalizing A with
  | zero =>
    obtain ⟨B, hB, hb⟩ := coefficient_bounds h₁
    refine ⟨2 * B, by positivity, ?_⟩
    filter_upwards [hb] with z hz
    rw [Classic]
    refine ⟨fun x => (hz.1 x).trans (by linarith), fun x y => (hz.2 x y).trans ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (chord_le_power a x y) hB.le).trans_eq (by ring)
  | succ k ih =>
    obtain ⟨B, hB, hb⟩ := ih hA h₁
    have hd (i : Fin 3) := ih (angularD_smooth hA i)
      (fun x => (angularD_smooth hA i x).of_le (by simp))
    obtain ⟨C, _, hc⟩ := Classic.uniform
      (u := fun i z x => angularD A i (z,x)) hd
    obtain ⟨δ, hδ, hr⟩ := collar_smooth h₁
    refine ⟨max B C, lt_max_of_lt_left hB, ?_⟩
    filter_upwards [hb, hc, Ioo_mem_nhdsGT hδ] with z h₀ h₁ hz
    have hz' : z ∈ Metric.closedBall (0:ℝ) δ := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hz.1]
      exact hz.2.le
    rw [Classic]
    exact ⟨h₀.mono (le_max_left _ _), extend_smooth (fun x => hr (z,x) ⟨hz',x.property⟩),
      fun i => (h₁ i).mono (le_max_right _ _)⟩

theorem normalized_classic (a : Exponent) (k : ℕ) {A : ℝ × Fit.E3 → End3}
    (hA : ∀ x : Sph, ContDiffAt ℝ ∞ A (0, (x:Fit.E3))) :
    ∃ B > 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ h : Sph → End3,
      (∀ x u, h x u = leading z ^ 2 • project (pt x) u + z ^ 3 • A (z,x) u) →
      close (Classic a k) (B * z ^ 3) (normalized z h) := by
  let M (i : Fin 3 × Fin 3) (p : ℝ × Fit.E3) := A p (basis i.2) i.1
  have hm (i : Fin 3 × Fin 3) (x : Sph) : ContDiffAt ℝ ∞ (M i) (0, (x:Fit.E3)) :=
    (CK.coord i.1).contDiff.contDiffAt.comp (0,(x:Fit.E3)) ((hA x).clm_apply contDiffAt_const)
  obtain ⟨B, hB, hb⟩ := Classic.uniform
    (u := fun i z x => M i (z,x)) (fun i => coefficient_classic a k (hm i))
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hb, Ioo_mem_nhdsGT zero_lt_one] with z h₀ hz
  have hl := (leading_bounds hz).1
  have hl' : leading z ≠ 0 := by linarith
  have ht := perturbation_bounds hz
  intro h hh i j
  have he (x : Sph) :
      normalized z h x (basis j) i - project (pt x) (basis j) i =
        perturbation z * M (i,j) (z,x) := by
    simp only [M, normalized, smul_apply, hh, Pi.add_apply, Pi.smul_apply, smul_eq_mul, perturbation]
    field_simp
    ring
  simp only [he]
  exact ((h₀ (i,j)).scale ht.1).mono ((mul_le_mul_of_nonneg_right ht.2 hB.le).trans_eq (by ring))

variable {h : Sph → End3} {φ : Sph ≃ₜ Sph} {s : C(Sph, ℝ)}

/-- The angular map and its inverse have regularity of order `k+1`. -/
def ConformalAt (k : ℕ) (h : Sph → End3) (s : C(Sph, ℝ)) (φ : Sph ≃ₜ Sph) : Prop :=
  ∃ F : V3 → V3, PositiveDiffeo F (k+1 : ℕ) ∧ (∀ x, pt (φ x) = F (pt x)) ∧
    ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
      h x u ⬝ᵥ v = (s (φ x)) ^ 2 *
        (fderiv ℝ F (pt x) u ⬝ᵥ fderiv ℝ F (pt x) v)

lemma ConformalAt.basic {k : ℕ} (hs : ConformalAt k h s φ) : Conformal h s φ := by
  obtain ⟨F, hd, he, hl⟩ := hs
  obtain ⟨ψ, G, hg, hψ, hG⟩ := hd.inverse
  have hn : 1 ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by simp
  exact ⟨F, ⟨fun x => (hd.smooth x).of_le hn, hd.positive, ψ, G, hg.of_le hn, hψ, hG⟩, he, hl⟩

lemma restore_classic {a : Sph → ℝ} {Y : V3 → V3} {r z : ℝ} {k : ℕ}
    (hz : z ∈ Ioo (0:ℝ) 1)
    (hf : Fits (Classic halfExponent k) r (normalized z h) a Y)
    (hρ : Classic halfExponent k r (fun x => Real.exp (a x) - 1))
    (hd : PositiveDiffeo (move Y) (k+1 : ℕ))
    (hφ : ∀ x, pt (φ x) = move Y (pt x)) :
    ∃ s : C(Sph, ℝ), (∀ x, 0 < s x ∧ |s x - leading z| ≤ r) ∧
      Classic halfExponent k r (fun x => s (φ x) - leading z) ∧ ConformalAt k h s φ := by
  let s : C(Sph, ℝ) := ⟨fun x => leading z * Real.exp (a (φ.symm x)),
    continuous_const.mul (((hf.1.lower (Nat.zero_le k)).2.continuous.comp φ.symm.continuous).rexp)⟩
  have hl : 0 < leading z := by linarith [(leading_bounds hz).1]
  have he : (fun x => s (φ x) - leading z) =
      (fun x => leading z * (Real.exp (a x) - 1)) := by
    funext x
    change leading z * Real.exp (a (φ.symm (φ x))) - _ = _
    rw [φ.symm_apply_apply, mul_sub_one]
  have hr : 0 ≤ r := (norm_nonneg _).trans ((hρ.lower (Nat.zero_le k)).1 north)
  have hb : Classic halfExponent k r (fun x => s (φ x) - leading z) := by
    rw [he]
    exact (hρ.scale hl.le).mono (mul_le_of_le_one_left hr (leading_bounds hz).2)
  refine ⟨s, fun x => ⟨mul_pos hl (Real.exp_pos _), ?_⟩, hb, move Y, hd, hφ,
    fun x u v hu hv => ?_⟩
  · have h₀ := (hb.lower (Nat.zero_le k)).1 (φ.symm x)
    simpa only [φ.apply_symm_apply, Real.norm_eq_abs] using h₀
  · have hm := hf.2.2.2.2.2 x u v hu hv
    simp only [normalized, smul_apply, smul_dotProduct, smul_eq_mul] at hm
    change _ = (leading z * Real.exp (a (φ.symm (φ x)))) ^ 2 * _
    rw [φ.symm_apply_apply, mul_pow, ← Real.exp_nat_mul]
    norm_num
    rw [mul_assoc, ← hm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), one_mul]

/-- For each fixed finite order the discrepancy of both the radius
and the angles is cubic in the defining function. -/
theorem aligned_fg_order (k : ℕ) (h : ℝ → Sph → End3) (A : ℝ × Fit.E3 → End3)
    (hA : ∀ x : Sph, ContDiffAt ℝ ∞ A (0, (x:Fit.E3)))
    (hh : ∀ᶠ z in 𝓝[>] (0:ℝ), (∀ x, h z x (pt x) = 0) ∧
      (∀ x u v, h z x u ⬝ᵥ v = h z x v ⬝ᵥ u) ∧
      ∀ x u, h z x u = (1 - z ^ 2 / 4) ^ 2 • project (pt x) u + z ^ 3 • A (z, x) u) :
    ∃ C > 0, ∃ scale : ℝ → C(Sph, ℝ), ∃ φ : ℝ → Sph ≃ₜ Sph, ∀ᶠ z in 𝓝[>] (0:ℝ),
      (∀ x, 0 < scale z x ∧ |scale z x - (1 - z ^ 2 / 4)| ≤ C * z ^ 3) ∧
      (∀ x, dist ((φ z).symm x) x ≤ C * z ^ 3) ∧
      Classic halfExponent k (C * z ^ 3) (fun x => scale z (φ z x) - leading z) ∧
      (∀ i, Classic halfExponent (k+1) (C * z ^ 3) (fun x => pt (φ z x) i - pt x i)) ∧
      ConformalAt k (h z) (scale z) (φ z) := by
  obtain ⟨B, hB, hb⟩ := normalized_classic halfExponent k hA
  obtain ⟨ε, hε, L, hL, hu⟩ := aligned_classical halfExponent k
  let C := (1 + ‖CK.lift‖) * (L * B)
  have hC : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun z : ℝ => B * z ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun z : ℝ => B * z ^ 3) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)
  refine ⟨C, hC, choose_aligned (P := fun z s φ =>
    (∀ x, 0 < s x ∧ |s x - (1 - z ^ 2 / 4)| ≤ C * z ^ 3) ∧
    (∀ x, dist (φ.symm x) x ≤ C * z ^ 3) ∧
    Classic halfExponent k (C * z ^ 3) (fun x => s (φ x) - leading z) ∧
    (∀ i, Classic halfExponent (k+1) (C * z ^ 3) (fun x => pt (φ x) i - pt x i)) ∧
    ConformalAt k (h z) s φ) ?_⟩
  filter_upwards [hh, hb, ht.eventually (gt_mem_nhds hε), Ioo_mem_nhdsGT zero_lt_one]
    with z hz hbz ht' h₀
  have hz' := h₀.1
  have hc := hbz (h z) hz.2.2
  have hn (x : Sph) : normalized z (h z) x (pt x) = 0 := by
    simp only [normalized, smul_apply, hz.1, smul_zero]
  have hs (x : Sph) (u v : V3) :
      normalized z (h z) x u ⬝ᵥ v = normalized z (h z) x v ⬝ᵥ u := by
    simp only [normalized, smul_apply, smul_dotProduct, hz.2.1]
  obtain ⟨a, Y, hf, hd, hρ, hF, _⟩ := hu _ (by positivity) ht' _ hn hs hc
  obtain ⟨φ, _, _, hφ, _⟩ := hd.inverse
  obtain ⟨s, hs, hs', hu'⟩ := restore_classic h₀ hf hρ hd hφ
  have hm : L * (B * z ^ 3) ≤ C * z ^ 3 := by
    unfold C
    rw [mul_assoc (1 + _), mul_assoc L]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  refine ⟨s, φ, fun x => ⟨(hs x).1, (hs x).2.trans hm⟩,
    fun x => (angle_error (by positivity) hφ (fun i => (hF i).lower (by omega)) x).trans ?_,
    hs'.mono hm, fun i => ?_, hu'⟩
  · unfold C
    rw [mul_assoc (1 + _), mul_assoc L]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  · simp only [hφ]
    exact (hF i).mono hm

/-- The three derivatives of the angular change needed to transform
Gauss curvature, in addition to the aligned zeroth-order estimates. -/
theorem aligned_fg_classical (h : ℝ → Sph → End3) (A : ℝ × Fit.E3 → End3)
    (hA : ∀ x : Sph, ContDiffAt ℝ ∞ A (0, (x:Fit.E3)))
    (hh : ∀ᶠ z in 𝓝[>] (0:ℝ), (∀ x, h z x (pt x) = 0) ∧
      (∀ x u v, h z x u ⬝ᵥ v = h z x v ⬝ᵥ u) ∧
      ∀ x u, h z x u = (1 - z ^ 2 / 4) ^ 2 • project (pt x) u + z ^ 3 • A (z, x) u) :
    ∃ C > 0, ∃ scale : ℝ → C(Sph, ℝ), ∃ φ : ℝ → Sph ≃ₜ Sph, ∀ᶠ z in 𝓝[>] (0:ℝ),
      (∀ x, 0 < scale z x ∧ |scale z x - (1 - z ^ 2 / 4)| ≤ C * z ^ 3) ∧
      (∀ x, dist ((φ z).symm x) x ≤ C * z ^ 3) ∧
      Conformal (h z) (scale z) (φ z) ∧
      ∃ F : V3 → V3, PositiveDiffeo F (3:ℕ) ∧ (∀ x, pt (φ z x) = F (pt x)) ∧
        ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
          h z x u ⬝ᵥ v = (scale z (φ z x)) ^ 2 *
            (fderiv ℝ F (pt x) u ⬝ᵥ fderiv ℝ F (pt x) v) := by
  obtain ⟨C, hC, s, φ, hs⟩ := aligned_fg_order 2 h A hA hh
  refine ⟨C, hC, s, φ, ?_⟩
  filter_upwards [hs] with z hz
  exact ⟨hz.1, hz.2.1, hz.2.2.2.2.basic, hz.2.2.2.2⟩

end AdS

end

end NullPenrose.Uniformization