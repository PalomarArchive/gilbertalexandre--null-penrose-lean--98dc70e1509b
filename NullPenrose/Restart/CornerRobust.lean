module

public import NullPenrose.Restart.CornerNormalize

/-!
# Open hyperbolicity and convex continuation near the characteristic axes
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

theorem positive_of_unit {A : Coeff} (h : ∀ x ∈ Metric.sphere (0:Space) 1,
    0 < ∑ i, ∑ j, A i j * x i * x j) : Positive A := by
  intro x hx
  have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0:Space) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)
  have he : (∑ i, ∑ j, A i j * (‖x‖⁻¹ • x) i * (‖x‖⁻¹ • x) j) =
      (‖x‖⁻¹)^2 * ∑ i, ∑ j, A i j * x i * x j := by
    simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hh := h _ hs
  rw [he] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)

theorem positive_open : IsOpen {A : Coeff | Positive A} := by
  rw [isOpen_iff_forall_mem_open]
  intro A hA
  let D := {z : Coeff × Space | 0 < ∑ i, ∑ j, z.1 i j * z.2 i * z.2 j}
  have ho : IsOpen D := isOpen_lt continuous_const (by fun_prop)
  have h : ({A} : Set Coeff) ×ˢ Metric.sphere (0:Space) 1 ⊆ D := by
    rintro ⟨B,x⟩ ⟨hB,hx⟩
    have : B = A := hB
    subst B
    exact hA x (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hx).trans_ne one_ne_zero))
  obtain ⟨U,V,hU,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho h
  exact ⟨U,fun B hu => positive_of_unit (fun x hx => show (B,x) ∈ D from h₃ ⟨hu,h₂ hx⟩),hU,h₁ rfl⟩

def Robust (L : ℝ) (A : Symbol) : Prop :=
  lapse L A ∈ Ioo 1 3 ∧ Positive (sectionMatrix L A)

theorem robust_open (L : ℝ) : IsOpen {A | Robust L A} :=
  ((lapse_smooth L).continuous.isOpen_preimage _ isOpen_Ioo).inter
    ((sectionMatrix_smooth L).continuous.isOpen_preimage _ positive_open)

theorem Canonical.robust {L : ℝ} (hL : 0 < L) {A : Symbol} (h : Canonical A) :
    Robust L A := by
  refine ⟨?_,h.section_positive hL⟩
  rw [h.lapse_value]
  exact ⟨by norm_num,by norm_num⟩

def product : Symbol :=
  ![![0,-1,0,0],![-1,0,0,0],![0,0,1,0],![0,0,0,1]]

theorem product_canonical : Canonical product where
  symmetric i j := by fin_cases i <;> fin_cases j <;> rfl
  uu := rfl
  vv := rfl
  uv := by norm_num [cross,product]
  xu := by funext i; fin_cases i <;> simp [shift,cross,product]
  xv := by funext i; fin_cases i <;> simp [shift,cross,product]
  positive w hw := by
    simp [block,product,Fin.sum_univ_two]
    by_cases h : w 0 = 0
    · have h' : w 1 ≠ 0 := fun h' => hw (by funext i; fin_cases i <;> assumption)
      simpa [h] using mul_self_pos.mpr h'
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

/-- Convex interpolation in the inverse metric, where the principal
symbol depends linearly on the components. -/
def interpolate (s : ℝ) (A : Symbol) : Symbol := s • A + (1-s) • product

theorem interpolate_zero (A : Symbol) : interpolate 0 A = product := by simp [interpolate]

theorem interpolate_one (A : Symbol) : interpolate 1 A = A := by simp [interpolate]

theorem transform_interpolate (L s : ℝ) (A : Symbol) :
    transform L (interpolate s A) = s • transform L A + (1-s) • transform L product := by
  funext i j
  simp only [transform,interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]

theorem interpolated_symmetry {A : Symbol} (h : ∀ i j, A i j = A j i) (s : ℝ) :
    ∀ i j, interpolate s A i j = interpolate s A j i := by
  intro i j
  simp only [interpolate,Pi.add_apply,Pi.smul_apply]
  rw [h i j,product_canonical.symmetric i j]

theorem Robust.blended {A : Symbol} {L s : ℝ} (hL : 0 < L) (h : Robust L A)
    (hs : s ∈ Icc 0 1) : Robust L (interpolate s A) := by
  have h₀ := product_canonical.robust hL
  have ht := transform_interpolate L s A
  have he : lapse L (interpolate s A) = s * lapse L A + (1-s) * lapse L product := by
    simp only [lapse,ht,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hh : sectionMatrix L (interpolate s A) =
      s • sectionMatrix L A + (1-s) • sectionMatrix L product := by
    funext i j
    simp only [sectionMatrix,ht,Pi.add_apply,Pi.smul_apply]
  refine ⟨?_,?_⟩
  · rw [he]
    exact (convex_Ioo (1:ℝ) 3) h.1 h₀.1 hs.1 (sub_nonneg.mpr hs.2) (by ring)
  · rw [hh]
    exact Lattice.convex_positive h.2 h₀.2 hs.1 hs.2

theorem contract_interpolate (s : ℝ) (A : Symbol) (H : Slot → Slot → F) :
    contract (interpolate s A) H =
      s • contract A H + (1-s) • contract product H := by
  simp only [contract,interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_smul,Finset.smul_sum,smul_smul,Finset.sum_add_distrib]

theorem Canonical.blended {A : Symbol} {s : ℝ}
    (h : Canonical A) (hs : s ∈ Icc 0 1) : Canonical (interpolate s A) := by
  have hp := product_canonical
  refine ⟨interpolated_symmetry h.symmetric s,?_,?_,?_,?_,?_,?_⟩
  · simp [Chart.interpolate,h.uu,hp.uu]
  · simp [Chart.interpolate,h.vv,hp.vv]
  · have he : cross (Chart.interpolate s A) 1 0 =
        s * cross A 1 0 + (1-s) * cross product 1 0 := by
      simp only [cross,Chart.interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he,h.uv,hp.uv]
    ring
  · funext i
    change cross (Chart.interpolate s A) 1 i.succ.succ = 0
    have hx : cross A 1 i.succ.succ = 0 := congrFun h.xu i
    have hy : cross product 1 i.succ.succ = 0 := congrFun hp.xu i
    simp only [cross,Chart.interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hx hy ⊢
    linear_combination s*hx + (1-s)*hy
  · funext i
    change cross (Chart.interpolate s A) 0 i.succ.succ = 0
    have hx : cross A 0 i.succ.succ = 0 := congrFun h.xv i
    have hy : cross product 0 i.succ.succ = 0 := congrFun hp.xv i
    simp only [cross,Chart.interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hx hy ⊢
    linear_combination s*hx + (1-s)*hy
  · intro w hw
    have ha := h.positive w hw
    have hb := hp.positive w hw
    simp only [block,Chart.interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] at ha hb ⊢
    by_cases h₀ : s = 0
    · simpa [h₀] using hb
    exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs.1 (Ne.symm h₀)) ha)
      (mul_nonneg (sub_nonneg.mpr hs.2) hb.le)

end Chart

end

end NullPenrose.Characteristic.Goursat
