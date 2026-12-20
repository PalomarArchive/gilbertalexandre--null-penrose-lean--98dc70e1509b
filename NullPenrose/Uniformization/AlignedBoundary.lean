module

public import NullPenrose.Uniformization.AlignedSky

/-!
# Uniformizing a conformally compact angular metric

Write the compactified angular metric as the round tensor multiplied
by `(1 - z²/4)²`, plus `z³` times a regular tensor. A common angular
Lipschitz bound for the latter follows from its ambient first jet
at the boundary. After dividing out the scalar leading term the
non-zonal uniformization gives aligned angles and the radius in those
angles, with uniform errors of order `z³`.
-/

@[expose] public section

set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.AdS

noncomputable section

open Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.Potential
open CK Sky GeometricPullback

lemma lipschitz_compact {B D : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {K : Set B} (hK : IsCompact K)
    {f : B → D} (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ L > (0:ℝ), ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y := by
  have hl : LocallyLipschitzOn K f := by
    intro x hx
    obtain ⟨L, V, hV, h⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hV, h⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact hK
  refine ⟨L + 1, by positivity, fun x hx y hy => ?_⟩
  rw [← dist_eq_norm]
  exact (hL.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

/-- Lipschitz control of the boundary coefficient before composition
with the aligned angular inverse. -/
theorem boundary_lipschitz {Htt : Fit.E3 → ℝ} (hH : ∀ x : Sph, ContDiffAt ℝ 1 Htt (x:Fit.E3)) :
    ∃ L > 0, ∀ x y : Sph, |Htt x - Htt y| ≤ L * dist x y := by
  obtain ⟨L, hL, h⟩ := lipschitz_compact (isCompact_sphere (0:Fit.E3) 1)
    (fun x hx => hH ⟨x, hx⟩)
  exact ⟨L, hL, fun x y => h x x.property y y.property⟩

lemma collar_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {A : ℝ × Fit.E3 → D}
    (hA : ∀ x : Sph, ContDiffAt ℝ 1 A (0, (x:Fit.E3))) :
    ∃ δ > 0, ∀ p ∈ Metric.closedBall (0:ℝ) δ ×ˢ Sph, ContDiffAt ℝ 1 A p := by
  let O := {p | ContDiffAt ℝ 1 A p}
  have ho : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro p h
    exact ContDiffAt.eventually (show ContDiffAt ℝ 1 A p from h) (by simp)
  have hp : {(0:ℝ)} ×ˢ Sph ⊆ O := by
    rintro ⟨z, x⟩ ⟨hz, hx⟩
    change z = 0 at hz
    subst z
    exact hA ⟨x, hx⟩
  obtain ⟨U, V, hU, _, hu, hv, hs⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    (isCompact_sphere (0:Fit.E3) 1) ho hp
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hU.mem_nhds (hu (mem_singleton (0:ℝ))))
  exact ⟨δ, hδ, fun p hp => hs ⟨hsub hp.1, hv hp.2⟩⟩

/-- Angular bounds with a common collar and a common constant. -/
theorem coefficient_bounds {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {A : ℝ × Fit.E3 → D}
    (hA : ∀ x : Sph, ContDiffAt ℝ 1 A (0, (x:Fit.E3))) :
    ∃ B > (0:ℝ), ∀ᶠ z in 𝓝[>] (0:ℝ), (∀ x : Sph, ‖A (z, x)‖ ≤ B) ∧
      ∀ x y : Sph, ‖A (z, x) - A (z, y)‖ ≤ B * dist x y := by
  obtain ⟨δ, hδ, hr⟩ := collar_smooth hA
  let K := Metric.closedBall (0:ℝ) δ ×ˢ Sph
  have hk : IsCompact K := (isCompact_closedBall (0:ℝ) δ).prod (isCompact_sphere (0:Fit.E3) 1)
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn
    (f := A) (fun p hp => (hr p hp).continuousAt.continuousWithinAt)
  obtain ⟨L, hL, hl⟩ := lipschitz_compact hk hr
  refine ⟨max L M, lt_max_of_lt_left hL, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
  have hz' : z ∈ Metric.closedBall (0:ℝ) δ := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hz.1]
    exact hz.2.le
  refine ⟨fun x => (hM (z,x) ⟨hz', x.property⟩).trans (le_max_right _ _), fun x y => ?_⟩
  refine (hl (z,x) ⟨hz', x.property⟩ (z,y) ⟨hz', y.property⟩).trans ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg

lemma entry_bound (A : End3) (i j : Fin 3) : ‖A (basis j) i‖ ≤ ‖A‖ := by
  refine (norm_le_pi_norm _ i).trans ((A.le_opNorm _).trans ?_)
  simp [basis, Pi.norm_single]

/-- Compactifying scalar factor. -/
def leading (z : ℝ) : ℝ := 1 - z ^ 2 / 4

lemma leading_bounds {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : 1/2 ≤ leading z ∧ leading z ≤ 1 := by
  unfold leading
  constructor <;> nlinarith [hz.1, hz.2]

def normalized (z : ℝ) (h : Sph → End3) (x : Sph) : End3 :=
  (leading z ^ 2)⁻¹ • h x

/-- Remainder coefficient after removing the angular scalar factor. -/
def perturbation (z : ℝ) : ℝ := z ^ 3 / leading z ^ 2

lemma perturbation_bounds {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    0 ≤ perturbation z ∧ perturbation z ≤ 4 * z ^ 3 := by
  have hl : 1 / 2 ≤ leading z := (leading_bounds hz).1
  have hz' := hz.1
  unfold perturbation
  refine ⟨by positivity, (div_le_iff₀ (by nlinarith : 0 < leading z ^ 2)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (show 1 / 4 ≤ leading z ^ 2 by nlinarith)
    (show 0 ≤ z ^ 3 by positivity)]

lemma normalized_close {B z : ℝ} (hB : 0 ≤ B) (hz : z ∈ Ioo (0:ℝ) 1)
    {h A : Sph → End3} (hA : ∀ x, ‖A x‖ ≤ B)
    (hL : ∀ x y, ‖A x - A y‖ ≤ B * dist x y)
    (hh : ∀ x u, h x u = leading z ^ 2 • project (pt x) u + z ^ 3 • A x u) :
    close (Classic halfExponent 0) (8 * B * z ^ 3) (normalized z h) := by
  have hl := (leading_bounds hz).1
  have hl' : leading z ≠ 0 := by linarith
  have ht := perturbation_bounds hz
  have he (x : Sph) (i j : Fin 3) :
      normalized z h x (basis j) i - project (pt x) (basis j) i =
        perturbation z * A x (basis j) i := by
    simp only [normalized, smul_apply, hh, Pi.add_apply, Pi.smul_apply, smul_eq_mul, perturbation]
    field_simp
    ring
  intro i j
  simp only [he, Classic]
  constructor
  · intro x
    rw [norm_mul, Real.norm_of_nonneg ht.1]
    refine (mul_le_mul ht.2 ((entry_bound _ i j).trans (hA x)) (norm_nonneg _) ?_).trans ?_
    · exact ht.1.trans ht.2
    · have hz' := hz.1
      nlinarith [show 0 ≤ B * z ^ 3 by positivity]
  · intro x y
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg ht.1]
    have hb : ‖A x (basis j) i - A y (basis j) i‖ ≤
        B * (2 * ‖(x : Fit.E3) - y‖ ^ halfExponent.val) := by
      refine (entry_bound (A x - A y) i j).trans ((hL x y).trans ?_)
      rw [Subtype.dist_eq, dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (chord_le_power _ _ _) hB
    exact (mul_le_mul ht.2 hb (norm_nonneg _) (ht.1.trans ht.2)).trans_eq (by ring)

/-- The physical angular metric uniformizes with the reported scale
evaluated in the new coordinates. The change of angle and its inverse
are genuine orientation-preserving spherical diffeomorphisms. -/
def Conformal (h : Sph → End3) (scale : C(Sph, ℝ)) (φ : Sph ≃ₜ Sph) : Prop :=
  ∃ F : V3 → V3, PositiveDiffeo F ∧ (∀ x, pt (φ x) = F (pt x)) ∧
    ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
      h x u ⬝ᵥ v = (scale (φ x)) ^ 2 *
        (fderiv ℝ F (pt x) u ⬝ᵥ fderiv ℝ F (pt x) v)

lemma angle_error {F : V3 → V3} {φ : Sph ≃ₜ Sph}
    {r : ℝ} (hr : 0 ≤ r) (hφ : ∀ x, pt (φ x) = F (pt x))
    (hF : ∀ i, Classic halfExponent 1 r (fun x => F (pt x) i - pt x i)) (x : Sph) :
    dist (φ.symm x) x ≤ ‖CK.lift‖ * r := by
  let y := φ.symm x
  have he : pt x = F (pt y) := by rw [← hφ, show φ y = x from φ.apply_symm_apply x]
  have h : ‖pt x - pt y‖ ≤ r := by
    rw [he]
    exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => (hF i).1.1 y
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm, ← lift_pt, ← lift_pt (φ.symm x), ← map_sub]
  exact (CK.lift.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma restore_scale {h : Sph → End3} {a : Sph → ℝ} {Y : V3 → V3} {r z : ℝ}
    (hz : z ∈ Ioo (0:ℝ) 1)
    (hf : Fits (Classic halfExponent 0) r (normalized z h) a Y)
    (hρ : Classic halfExponent 0 r (fun x => Real.exp (a x) - 1))
    (hd : PositiveDiffeo (move Y))
    {φ : Sph ≃ₜ Sph} (hφ : ∀ x, pt (φ x) = move Y (pt x)) :
    ∃ scale : C(Sph, ℝ), (∀ x, 0 < scale x ∧ |scale x - leading z| ≤ r) ∧
      Conformal h scale φ := by
  let scale : C(Sph, ℝ) := ⟨fun x => leading z * Real.exp (a (φ.symm x)),
    continuous_const.mul ((hf.1.2.continuous.comp φ.symm.continuous).rexp)⟩
  have hl : 0 < leading z := by linarith [(leading_bounds hz).1]
  refine ⟨scale, fun x => ⟨mul_pos hl (Real.exp_pos _), ?_⟩, move Y, hd, hφ,
    fun x u v hu hv => ?_⟩
  · change |leading z * Real.exp (a (φ.symm x)) - leading z| ≤ r
    rw [← mul_sub_one, abs_mul, abs_of_pos hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) (leading_bounds hz).2).trans (hρ.1 _)
  · have hm := hf.2.2.2.2.2 x u v hu hv
    simp only [normalized, smul_apply, smul_dotProduct, smul_eq_mul] at hm
    change _ = (leading z * Real.exp (a (φ.symm (φ x)))) ^ 2 * _
    rw [φ.symm_apply_apply, mul_pow, ← Real.exp_nat_mul]
    norm_num
    rw [mul_assoc, ← hm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), one_mul]

lemma choose_aligned {P : ℝ → C(Sph, ℝ) → (Sph ≃ₜ Sph) → Prop}
    (h : ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ s φ, P z s φ) :
    ∃ s : ℝ → C(Sph, ℝ), ∃ φ : ℝ → Sph ≃ₜ Sph, ∀ᶠ z in 𝓝[>] (0:ℝ), P z (s z) (φ z) := by
  have hall : ∀ z, (∃ s φ, P z s φ) → ∃ s φ, P z s φ := fun _ => id
  choose! s φ hs using hall
  exact ⟨s, φ, h.mono hs⟩

/-- Uniformization and alignment in a single collar, derived from a
first jet of the coefficient of `z³`. The radius is expressed in the
uniformized coordinates so it is ready for the boundary integrals. -/
theorem aligned_fg (h : ℝ → Sph → End3) (A : ℝ × Fit.E3 → End3)
    (hA : ∀ x : Sph, ContDiffAt ℝ 1 A (0, (x:Fit.E3)))
    (hh : ∀ᶠ z in 𝓝[>] (0:ℝ), (∀ x, h z x (pt x) = 0) ∧
      (∀ x u v, h z x u ⬝ᵥ v = h z x v ⬝ᵥ u) ∧
      ∀ x u, h z x u = (1 - z ^ 2 / 4) ^ 2 • project (pt x) u + z ^ 3 • A (z, x) u) :
    ∃ C > 0, ∃ scale : ℝ → C(Sph, ℝ), ∃ φ : ℝ → Sph ≃ₜ Sph, ∀ᶠ z in 𝓝[>] (0:ℝ),
      (∀ x, 0 < scale z x ∧ |scale z x - (1 - z ^ 2 / 4)| ≤ C * z ^ 3) ∧
      (∀ x, dist ((φ z).symm x) x ≤ C * z ^ 3) ∧ Conformal (h z) (scale z) (φ z) := by
  obtain ⟨B, hB, hb⟩ := coefficient_bounds hA
  obtain ⟨ε, hε, L, hL, hu⟩ := aligned_classical halfExponent 0
  let C := (1 + ‖CK.lift‖) * (L * (8 * B))
  have hC : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun z : ℝ => 8 * B * z ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun z : ℝ => 8 * B * z ^ 3) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)
  have he : ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ scale : C(Sph, ℝ), ∃ φ : Sph ≃ₜ Sph,
      (∀ x, 0 < scale x ∧ |scale x - (1 - z ^ 2 / 4)| ≤ C * z ^ 3) ∧
      (∀ x, dist (φ.symm x) x ≤ C * z ^ 3) ∧ Conformal (h z) scale φ := by
    filter_upwards [hh, hb, ht.eventually (gt_mem_nhds hε), Ioo_mem_nhdsGT zero_lt_one]
      with z hz hbz ht' h₀
    have hz' := h₀.1
    have hc := normalized_close hB.le h₀ hbz.1 hbz.2 hz.2.2
    have hn (x : Sph) : normalized z (h z) x (pt x) = 0 := by
      simp only [normalized, smul_apply, hz.1, smul_zero]
    have hs (x : Sph) (u v : V3) :
        normalized z (h z) x u ⬝ᵥ v = normalized z (h z) x v ⬝ᵥ u := by
      simp only [normalized, smul_apply, smul_dotProduct, hz.2.1]
    obtain ⟨a, Y, hf, hd, hρ, hF, _⟩ := hu _ (by positivity) ht' _ hn hs hc
    obtain ⟨φ, _, _, hφ, _⟩ := hd.inverse
    obtain ⟨s, hs, hs'⟩ := restore_scale h₀ hf hρ hd hφ
    refine ⟨s, φ, fun x => ⟨(hs x).1, (hs x).2.trans ?_⟩,
      fun x => (angle_error (by positivity) hφ hF x).trans ?_, hs'⟩
    · unfold C
      rw [mul_assoc (1 + _), mul_assoc L]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
    · unfold C
      rw [mul_assoc (1 + _), mul_assoc L]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  exact ⟨C, hC, choose_aligned he⟩

end

end NullPenrose.Uniformization.AdS
