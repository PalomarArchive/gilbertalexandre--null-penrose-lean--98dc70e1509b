module

public import NullPenrose.Characteristic.QuasilinearAxis

/-!
# Weighted domain of dependence on a periodic angular cylinder

The longitudinal boundaries of the box may lie outside the support of
the solution or of the multiplier.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Point → Bilinear F} {A : Axis → Point → (F →L[ℝ] F)}
  {u : Point → F} {p : Point} {x : Space} {η : Point → ℝ}
  {b l r t M : ℝ}

def low (l : ℝ) : Space := Function.update (fun _ => -1) 0 l

def high (r : ℝ) : Space := Function.update (fun _ => 1) 0 r

@[simp] theorem low_zero (l : ℝ) : low l 0 = l := by simp [low]

@[simp] theorem high_zero (r : ℝ) : high r 0 = r := by simp [high]

def slab (b l r : ℝ) : Set Point := Icc ((0 : ℝ),low l) (b,high r)

theorem slab_time (hp : p ∈ slab b l r) : p.1 ∈ Icc 0 b := ⟨hp.1.1,hp.2.1⟩

theorem slab_z (hp : p ∈ slab b l r) : p.2 0 ∈ Icc l r :=
  ⟨by simpa using hp.1.2 0, by simpa using hp.2.2 0⟩

theorem slab_sub (h : t ≤ b) : slab t l r ⊆ slab b l r :=
  Icc_subset_Icc_right ⟨h,le_rfl⟩

theorem slab_compact (b l r : ℝ) : IsCompact (slab b l r) := isCompact_Icc

def AngularPeriodic {G : Type*} (f : Point → G) : Prop :=
  ∀ (p : Point) (z : Axis → ℤ), z 0 = 0 → f (translate p z) = f p

/-- One compact period box suffices for the analytic bounds.
Periodicity is required only in the two angular variables. -/
structure Cylinder (H : Point → Bilinear F) (A : Axis → Point → (F →L[ℝ] F))
    (u : Point → F) (b l r : ℝ) : Prop where
  symmetric : ∀ p ∈ slab b l r, Symmetrizes H A p
  regular : ∀ p ∈ slab b l r, ContDiffAt ℝ 1 u p
  periodic : AngularPeriodic u
  lateral : ∀ j, AngularPeriodic (spatialFlux H A u j)
  initial : ∀ y ∈ Icc (low l) (high r), u (0,y) = 0

theorem AngularPeriodic.flux (hH : AngularPeriodic H) (hA : ∀ j, AngularPeriodic (A j))
    (hu : AngularPeriodic u) (j : Axis) : AngularPeriodic (spatialFlux H A u j) := by
  intro p z hz
  simp [spatialFlux, quadratic, Propagation.flux, hH p z hz, hA j p z hz, hu p z hz]

theorem AngularPeriodic.phase_cutoff (k d C ε : ℝ) :
    AngularPeriodic (cutoff C ε (phase k d)) := by
  intro p z hz
  simp [cutoff, phase, discount, translate, hz]

theorem AngularPeriodic.prod {ψ : Point → ℝ} (hη : AngularPeriodic η) (hψ : AngularPeriodic ψ) :
    AngularPeriodic (η * ψ) := fun p z hz => by simp [hη p z hz, hψ p z hz]

theorem transverse_shift {j : Axis} (hj : j ≠ 0) (hp : p.2 j = low l j) :
    (p.1,Function.update p.2 j (high r j)) = translate p (Pi.single j 2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases h : i = j
  · subst i
    simp [translate, hp, low, high, Function.update_of_ne hj]
    norm_num
  · simp [translate, Pi.single_apply, h]

theorem Cylinder.matches (h : Cylinder H A u b l r) (ht : t ≤ b)
    (hη : AngularPeriodic η)
    (hend : ∀ p ∈ slab b l r, p.2 0 = l ∨ p.2 0 = r → η p = 0 ∨ u p = 0) :
    Matches (multiply η (spatialFlux H A u)) 0 t (low l) (high r) := by
  intro j p hp hj
  rcases eq_or_ne j 0 with rfl | hj'
  · have hq : (p.1, Function.update p.2 0 (high r 0)) ∈ slab b l r :=
      slab_sub ht (update_box hp ⟨hj ▸ hp.2.2 0, le_rfl⟩)
    have hv (q : Point) (hq : q ∈ slab b l r) (hz : q.2 0 = l ∨ q.2 0 = r) :
        multiply η (spatialFlux H A u) 0 q = 0 := by
      rcases hend q hq hz with hm | hm
      · simp [multiply,hm]
      simp [multiply,spatialFlux,quadratic,hm]
    exact (hv _ hq (Or.inr (by simp))).trans
      (hv _ (slab_sub ht hp) (Or.inl (by simpa using hj))).symm
  rw [transverse_shift hj' hj]
  exact (hη.prod (h.lateral j)) p _ (by simp [Ne.symm hj'])

theorem shift_inside (x : Space) (hx : x 0 ∈ Ioo l r) (t : ℝ) :
    ∃ z : Axis → ℤ, z 0 = 0 ∧ (∀ i, low l i < (translate (t,x) z).2 i) ∧
      ∀ i, (translate (t,x) z).2 i < high r i := by
  let z := Function.update (fun i => -⌊x i⌋) 0 0
  have hz : z 0 = 0 := Function.update_self _ _ _
  refine ⟨z,hz,fun i => ?_,fun i => ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi
    · simpa [translate,hz] using hx.1
    simp only [translate, low, z, Function.update_of_ne hi, Int.cast_neg]
    linarith [Int.floor_le (x i)]
  · rcases eq_or_ne i 0 with rfl | hi
    · simpa [translate,hz] using hx.2
    simp only [translate, high, z, Function.update_of_ne hi, Int.cast_neg]
    linarith [Int.lt_floor_add_one (x i)]

theorem Cylinder.vanish [FiniteDimensional ℝ F] (h : Cylinder H A u b l r)
    (hη : ContDiff ℝ 1 η) (hn : ∀ q, 0 ≤ η q) (hper : AngularPeriodic η)
    (hend : ∀ p ∈ slab b l r, p.2 0 = l ∨ p.2 0 = r → η p = 0 ∨ u p = 0)
    (ha : ∀ p ∈ slab b l r, 0 < η p → u p ≠ 0 → Admissible H A η 0 p)
    (hd : ∀ p ∈ slab b l r, 0 < η p → u p ≠ 0 → ‖residual A u p‖ ≤ M * ‖u p‖)
    (ht : t ∈ Icc 0 b) (hx : x 0 ∈ Ioo l r) (hp : 0 < η (t,x)) : u (t,x) = 0 := by
  obtain ⟨z,hz,h₁,h₂⟩ := shift_inside x hx t
  rw [← h.periodic _ z hz]
  have hp' : 0 < η (translate (t,x) z) := by rwa [hper _ _ hz]
  exact weighted ht.1 h₁ h₂ (fun _ hq => h.symmetric _ (slab_sub ht.2 hq))
    (fun _ hq => h.regular _ (slab_sub ht.2 hq)) (fun _ _ => hη.contDiffAt) hn
    (h.matches ht.2 hper hend) (fun _ hq => ha _ (slab_sub ht.2 hq))
    (fun _ hq => hd _ (slab_sub ht.2 hq)) (fun y hy _ => h.initial y hy) hp'

end Propagation

end NullPenrose.Characteristic.Quasilinear
