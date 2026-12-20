module

public import NullPenrose.Characteristic.QuasilinearCone

/-!
# Characteristic boundary terms on a two-sided wedge

The transformed longitudinal flux vanishes when the current is tangent
to each null face. Angular periodicity cancels the other boundary terms.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

variable {p : Point} {L b t M : ℝ} {e : Point → ℝ} {J : Axis → Point → ℝ}

def wedge (L b : ℝ) : Set Point :=
  {p | p.1 ∈ Icc 0 b ∧ -p.1 ≤ L * p.2 0 ∧ L * p.2 0 ≤ p.1}

@[simp] theorem cone_time_value (L : ℝ) (p : Point) : (cone L p).1 = p.1 := by
  rw [cone_apply]

@[simp] theorem cone_z_value (L : ℝ) (p : Point) : (cone L p).2 0 = p.1 * p.2 0 / L := by
  simp [cone_apply]

theorem cone_z (hL : 0 < L) (p : Point) : L * (cone L p).2 0 = p.1 * p.2 0 := by
  rw [cone_z_value, mul_div_cancel₀ _ hL.ne']

theorem cone_in_wedge (hL : 0 < L) (hp : p ∈ slab b (-1) 1) :
    cone L p ∈ wedge L b := by
  have hz := slab_z hp
  have ht := slab_time hp
  unfold wedge
  simp only [mem_ofPred_eq,cone_z hL,cone_time_value]
  exact ⟨ht,by simpa using mul_le_mul_of_nonneg_left hz.1 ht.1,
    by simpa using mul_le_mul_of_nonneg_left hz.2 ht.1⟩

def ambient (b : ℝ) := slab b (-(1/2)) (1/2)

theorem cone_in_ambient (hL : 0 < L) (hb : b < L/2) (hp : p ∈ slab b (-1) 1) :
    cone L p ∈ ambient b := by
  have hw := cone_in_wedge hL hp
  have h₁ : -(1/2) ≤ (cone L p).2 0 := le_of_mul_le_mul_left
    (by linarith [hw.1.2,hw.2.1] : L * -(1/2) ≤ L * (cone L p).2 0) hL
  have h₂ : (cone L p).2 0 ≤ 1/2 := le_of_mul_le_mul_left
    (by linarith [hw.1.2,hw.2.2] : L * (cone L p).2 0 ≤ L * (1/2)) hL
  refine ⟨⟨hw.1.1, fun i => ?_⟩, ⟨hw.1.2, fun i => ?_⟩⟩
  · rcases eq_or_ne i 0 with rfl | hi
    · simpa using h₁
    simpa [low,cone_apply,hi] using hp.1.2 i
  · rcases eq_or_ne i 0 with rfl | hi
    · simpa using h₂
    simpa [high,cone_apply,hi] using hp.2.2 i

theorem cone_translate {z : Axis → ℤ} (hz : z 0 = 0) (L : ℝ) (p : Point) :
    cone L (translate p z) = translate (cone L p) z := by
  ext i
  · simp [translate]
  by_cases hi : i = 0
  · simp [hi,translate,hz,cone_apply]
  simp [cone_apply,translate,hi]

theorem cone_reverse (hL : 0 < L) (ht : 0 < p.1) :
    cone L (p.1,Function.update p.2 0 (L * p.2 0 / p.1)) = p := by
  ext i
  · simp
  by_cases hi : i = 0
  · simp [hi]
    field_simp
  simp [cone_apply,hi]

/-- The boundary form of the energy current vanishes on both faces. -/
def NullTrace (e : Point → ℝ) (J : Axis → Point → ℝ) (L b : ℝ) : Prop :=
  ∀ p ∈ wedge L b, ∀ k : ℝ, k = -L ∨ k = L →
    p.1 + k * p.2 0 = 0 → e p - k * J 0 p = 0

theorem NullTrace.multiply {η : Point → ℝ} (hn : NullTrace e J L b) :
    NullTrace (η * e) (Propagation.multiply η J) L b := by
  intro p hp k hk hq
  simp only [Propagation.multiply, Pi.mul_apply]
  linear_combination η p * hn p hp k hk hq

theorem NullTrace.endpoints (hn : NullTrace e J L b) (hL : 0 < L)
    (hp : p ∈ slab b (-1) 1) (hz : p.2 0 = -1 ∨ p.2 0 = 1) : coneFlux L e J 0 p = 0 := by
  have h := hn _ (cone_in_wedge hL hp)
  rw [coneFlux, ite_eq_left rfl]
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply,tilt]
  rcases hz with hz | hz
  · have he := h L (Or.inr rfl) (by rw [cone_time_value,cone_z hL,hz]; ring)
    rw [hz]
    field_simp
    linarith
  · have he := h (-L) (Or.inl rfl) (by rw [cone_time_value,neg_mul,cone_z hL,hz]; ring)
    rw [hz]
    field_simp
    linarith

theorem NullTrace.matches (hn : NullTrace e J L b) (hL : 0 < L)
    (hJ : ∀ j, AngularPeriodic (J j)) (ht : t ≤ b) :
    Matches (coneFlux L e J) 0 t (low (-1)) (high 1) := by
  intro j p hp hj
  rcases eq_or_ne j 0 with rfl | hj'
  · have hq : (p.1,Function.update p.2 0 (high 1 0)) ∈ slab b (-1) 1 :=
      slab_sub ht (update_box hp ⟨hj ▸ hp.2.2 0,le_rfl⟩)
    exact (hn.endpoints hL hq (Or.inr (by simp))).trans
      (hn.endpoints hL (slab_sub ht hp) (Or.inl (by simpa using hj))).symm
  have hz : (Pi.single j (2:ℤ) : Axis → ℤ) 0 = 0 := by simp [Ne.symm hj']
  rw [transverse_shift hj' hj]
  simp only [coneFlux, ite_eq_right hj', coneEnergy, Pi.mul_apply, Function.comp_apply,
    cone_translate hz, hJ j _ _ hz]
  rfl

/-- Energy vanishes in the open wedge. The pulled-back time density
has a zero Jacobian at the corner, so no initial Cauchy data are used. -/
theorem cone_zero (hL : 0 < L) (hb : b < L/2)
    (he : ∀ q ∈ ambient b, ContDiffAt ℝ 1 e q)
    (hJ : ∀ q ∈ ambient b, ∀ i, ContDiffAt ℝ 1 (J i) q)
    (hper : AngularPeriodic e) (hpJ : ∀ j, AngularPeriodic (J j))
    (hn : NullTrace e J L b)
    (hd : ∀ q ∈ ambient b, q ∈ wedge L b → divergence e J q ≤ M * e q)
    (hpos : ∀ q ∈ ambient b, 0 ≤ e q)
    (ht : p.1 ≤ b) (hl : -p.1 < L * p.2 0) (hr : L * p.2 0 < p.1) : e p = 0 := by
  have ht' : 0 < p.1 := by linarith
  have hι (q : Point) (hq : q ∈ slab p.1 (-1) 1) : cone L q ∈ ambient b :=
    cone_in_ambient hL hb (slab_sub ht hq)
  let y := Function.update p.2 0 (L * p.2 0 / p.1)
  have hy : y 0 ∈ Ioo (-1 : ℝ) 1 := by
    rw [show y 0 = L * p.2 0 / p.1 from Function.update_self _ _ _]
    exact ⟨(lt_div_iff₀ ht').mpr (by linarith),(div_lt_iff₀ ht').mpr (by linarith)⟩
  obtain ⟨z,hz,h₁,h₂⟩ := shift_inside y hy p.1
  have h₃ (q : Point) (hq : q ∈ slab p.1 (-1) 1) :
      divergence (coneEnergy L e) (coneFlux L e J) q ≤ M * coneEnergy L e q := by
    have hq' := hι _ hq
    rw [cone_divergence (he _ hq') (hJ _ hq'),coneEnergy,Pi.mul_apply,
      Function.comp_apply,mul_left_comm M]
    exact mul_le_mul_of_nonneg_left
      (hd _ hq' (cone_in_wedge hL (slab_sub ht hq))) (div_nonneg (slab_time hq).1 hL.le)
  have h := zero_of_growth (e := coneEnergy L e) ht'.le h₁ h₂
    (fun q hq => coneEnergy_regular (he _ (hι q hq)))
    (fun q hq => coneFlux_regular (he _ (hι q hq)) (hJ _ (hι q hq)))
    (hn.matches hL hpJ ht) M h₃
    (fun x hx => mul_nonneg (div_nonneg ht'.le hL.le) (hpos _
      (hι (p.1,x) ⟨⟨ht'.le,hx.1⟩,⟨le_rfl,hx.2⟩⟩)))
    (fun x _ => by simp [coneEnergy,scale])
  change coneEnergy L e (translate (p.1,y) z) = 0 at h
  rw [coneEnergy, Pi.mul_apply,Function.comp_apply,cone_translate hz,hper _ _ hz] at h
  have h' : e (cone L (p.1,y)) = 0 := (mul_eq_zero.mp h).resolve_left
    (show scale L (translate (p.1,y) z) ≠ 0 from (div_pos ht' hL).ne')
  rwa [show cone L (p.1,y) = p from cone_reverse hL ht'] at h'

end Propagation

end NullPenrose.Characteristic.Quasilinear
