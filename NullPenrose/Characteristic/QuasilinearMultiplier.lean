module

public import NullPenrose.Characteristic.QuasilinearCurrent
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Finite propagation by multipliers

The multiplier follows the energy directions of the system. Exponential
time damping absorbs the bounded zero-order error before integration.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Point → Bilinear F} {A : Axis → Point → (F →L[ℝ] F)}
  {u : Point → F} {p : Point} {η e : Point → ℝ} {J : Axis → Point → ℝ}
  {a b M N : ℝ} {l r x : Space}

/-- Time component is the energy. The spatial flux has the opposite sign
from the matrices on the right-hand side of the evolution equation. -/
def ray (H : Point → Bilinear F) (A : Axis → Point → (F →L[ℝ] F)) (p : Point) (z : F) :
    Point := (H p z z, fun j => -flux H A j p z z)

theorem decompose (c : ℝ) (d : Space) :
    (c, fun j => -d j) = c • time - ∑ j, d j • space j := by
  ext i
  · simp [time, space, Prod.fst_sum]
  · simp [time, space, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

def divergence (e : Point → ℝ) (J : Axis → Point → ℝ) (p : Point) : ℝ :=
  fderiv ℝ e p time - ∑ j, fderiv ℝ (J j) p (space j)

def multiply (η : Point → ℝ) (J : Axis → Point → ℝ) (j : Axis) := η * J j

theorem divergence_mul (hη : ContDiffAt ℝ 1 η p)
    (he : ContDiffAt ℝ 1 e p) (hJ : ∀ j, ContDiffAt ℝ 1 (J j) p) :
    divergence (η * e) (multiply η J) p = η p * divergence e J p +
      fderiv ℝ η p (e p, fun j => -J j p) := by
  have h := hη.differentiableAt one_ne_zero
  unfold divergence multiply
  rw [decompose (e p) (fun j => J j p), fderiv_mul h (he.differentiableAt one_ne_zero)]
  simp_rw [fun j => fderiv_mul h ((hJ j).differentiableAt one_ne_zero)]
  simp only [add_apply, smul_apply, smul_eq_mul, map_sub, map_sum, map_smul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

def discount (K : ℝ) (p : Point) : ℝ := Real.exp (-K * p.1)

theorem discount_pos (K : ℝ) (p : Point) : 0 < discount K p := Real.exp_pos _

theorem regular_discount (K : ℝ) : ContDiff ℝ 1 (discount K) := by
  unfold discount
  fun_prop

theorem derivative_discount (K : ℝ) (p v : Point) :
    fderiv ℝ (discount K) p v = -K * discount K p * v.1 := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (-K)
  rw [show fderiv ℝ (discount K) p = _ from h.exp.fderiv]
  simp [discount]
  ring

theorem discount_monotone (K : ℝ) (he : ContDiffAt ℝ 1 e p)
    (hJ : ∀ j, ContDiffAt ℝ 1 (J j) p) (hd : divergence e J p ≤ K * e p) :
    fderiv ℝ (discount K * e) p (1,0) ≤
      ∑ j, fderiv ℝ (multiply (discount K) J j) p (0,Pi.single j 1) := by
  apply sub_nonpos.mp
  change divergence (discount K * e) (multiply (discount K) J) p ≤ 0
  rw [divergence_mul (regular_discount K).contDiffAt he hJ, derivative_discount]
  linarith only [mul_le_mul_of_nonneg_left hd (discount_pos K p).le]

theorem Matches.discounted (hm : Matches J a b l r) (K : ℝ) :
    Matches (multiply (discount K) J) a b l r := by
  intro j p hp hj
  simp only [multiply, Pi.mul_apply, hm _ _ hp hj, discount]

theorem zero_of_growth (hab : a ≤ b) (hl : ∀ i, l i < x i) (hr : ∀ i, x i < r i)
    (he : ∀ p ∈ Icc (a,l) (b,r), ContDiffAt ℝ 1 e p)
    (hJ : ∀ p ∈ Icc (a,l) (b,r), ∀ j, ContDiffAt ℝ 1 (J j) p)
    (hm : Matches J a b l r) (K : ℝ)
    (hd : ∀ p ∈ Icc (a,l) (b,r), divergence e J p ≤ K * e p)
    (hp : ∀ y ∈ Icc l r, 0 ≤ e (b,y)) (h₀ : ∀ y ∈ Icc l r, e (a,y) = 0) :
    e (b,x) = 0 := by
  have h := box_zero (e := discount K * e) hab hl hr
    (fun p h => (regular_discount K).contDiffAt.mul (he p h))
    (fun p h j => (regular_discount K).contDiffAt.mul (hJ p h j))
    (hm.discounted K) (fun p h => discount_monotone K (he p h) (hJ p h) (hd p h))
    (fun y hy => mul_nonneg (discount_pos _ _).le (hp y hy))
    (fun y hy => by simp [h₀ y hy])
  exact (mul_eq_zero.mp h).resolve_left (discount_pos _ _).ne'

def spatialFlux (H : Point → Bilinear F) (A : Axis → Point → (F →L[ℝ] F))
    (u : Point → F) (j : Axis) : Point → ℝ := quadratic (flux H A j) u

/-- The derivative along each energy direction can be absorbed as a
bounded multiple of the multiplier. Only its positive set contributes. -/
def Admissible (H : Point → Bilinear F) (A : Axis → Point → (F →L[ℝ] F))
    (η : Point → ℝ) (N : ℝ) (p : Point) : Prop :=
  ∀ z, fderiv ℝ η p (ray H A p z) ≤ N * η p * H p z z

theorem weighted_rate (h : Symmetrizes H A p) (hu : ContDiffAt ℝ 1 u p)
    (hη : ContDiffAt ℝ 1 η p) (h₀ : ∀ q, 0 ≤ η q)
    (ha : 0 < η p → u p ≠ 0 → Admissible H A η N p) (K : ℝ)
    (hd : 0 < η p → divergence (quadratic H u) (spatialFlux H A u) p ≤ K * quadratic H u p) :
    divergence (η * quadratic H u) (multiply η (spatialFlux H A u)) p ≤
      (K+N) * (η * quadratic H u) p := by
  rw [divergence_mul (J := spatialFlux H A u) hη (regular_quadratic h.regular hu)
    (fun j => regular_quadratic (h.regular_flux j) hu), Pi.mul_apply]
  change η p * _ + fderiv ℝ η p (ray H A p (u p)) ≤ _
  rcases (h₀ p).eq_or_lt with he | hp
  · have hm : IsLocalMin η p := Eventually.of_forall (fun q => he.symm.trans_le (h₀ q))
    simp [hm.fderiv_eq_zero, ← he]
  have ha' : fderiv ℝ η p (ray H A p (u p)) ≤ N * η p * H p (u p) (u p) := by
    rcases eq_or_ne (u p) 0 with hzero | hne
    · have h0 : ray H A p 0 = 0 := by ext <;> simp [ray]
      simp [hzero, h0]
    exact ha hp hne _
  calc
    _ ≤ η p * (K * quadratic H u p) + N * η p * H p (u p) (u p) :=
      add_le_add (mul_le_mul_of_nonneg_left (hd hp) hp.le) ha'
    _ = _ := by unfold quadratic; ring

/-- Domain of dependence with a spacetime multiplier. No bound is required
on the forcing in the complement of the positive set. -/
theorem weighted [FiniteDimensional ℝ F]
    (hab : a ≤ b) (hl : ∀ i, l i < x i) (hr : ∀ i, x i < r i)
    (hs : ∀ p ∈ Icc (a,l) (b,r), Symmetrizes H A p)
    (hu : ∀ p ∈ Icc (a,l) (b,r), ContDiffAt ℝ 1 u p)
    (hη : ∀ p ∈ Icc (a,l) (b,r), ContDiffAt ℝ 1 η p)
    (hn : ∀ q, 0 ≤ η q)
    (hm : Matches (multiply η (spatialFlux H A u)) a b l r)
    (ha : ∀ p ∈ Icc (a,l) (b,r), 0 < η p → u p ≠ 0 → Admissible H A η N p)
    (hd : ∀ p ∈ Icc (a,l) (b,r), 0 < η p → u p ≠ 0 → ‖residual A u p‖ ≤ M * ‖u p‖)
    (h₀ : ∀ y ∈ Icc l r, 0 < η (a,y) → u (a,y) = 0)
    (hx : 0 < η (b,x)) : u (b,x) = 0 := by
  obtain ⟨K, _, hk⟩ := energy_rate isCompact_Icc hs M
  have hz := zero_of_growth (e := η * quadratic H u) hab hl hr
    (fun p hp => (hη p hp).mul (regular_quadratic (hs p hp).regular (hu p hp)))
    (fun p hp j => (hη p hp).mul (regular_quadratic ((hs p hp).regular_flux j) (hu p hp)))
    hm (K+N) (fun p hp => weighted_rate (hs p hp) (hu p hp) (hη p hp) hn (ha p hp) K
      (fun h => by
        rcases eq_or_ne (u p) 0 with hz | hn'
        · unfold divergence spatialFlux
          rw [current_identity (hs _ hp) (hu _ hp)]
          simp [quadratic, hz]
        exact hk _ hp u (hu p hp) (hd p hp h hn')))
    (fun y hy => mul_nonneg (hn _) ((hs (b,y) ⟨⟨hab,hy.1⟩,⟨le_rfl,hy.2⟩⟩).nonneg _))
    (fun y hy => by
      rcases (hn (a,y)).eq_or_lt with he | hp
      · simp [← he]
      · simp [quadratic,h₀ y hy hp])
  have hp : (b,x) ∈ Icc (a,l) (b,r) :=
    ⟨⟨hab, fun i => (hl i).le⟩,⟨le_rfl, fun i => (hr i).le⟩⟩
  by_contra hne
  exact (mul_pos hx ((hs _ hp).positive _ hne)).ne' hz

end Propagation

end NullPenrose.Characteristic.Quasilinear
