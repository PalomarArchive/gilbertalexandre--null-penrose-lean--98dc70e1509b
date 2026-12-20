module

public import NullPenrose.Restart.CornerPrincipal

/-!
# The reduced wave symbol in Cauchy coordinates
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

def direction : Slot → Point := Fin.cases time step

def coords (p : Point) : Slot → ℝ := Fin.cases p.1 p.2

theorem decompose (p : Point) : (∑ i, coords p i • direction i) = p := by
  rw [Fin.sum_univ_succ]
  simp only [direction,coords,Fin.cases_zero,Fin.cases_succ]
  have h : (∑ i, p.2 i • step i) = ((0:ℝ),p.2) := by
    rw [Fin.sum_univ_three]
    ext i
    · simp [step]
    · fin_cases i <;> simp [step]
  rw [h]
  simp [time, Prod.mk_add_mk, Prod.smul_mk]

def secondForm (u : Point → F) (p : Point) := fderiv ℝ (fderiv ℝ u) p

theorem secondForm_eq {u : Point → F} {p : Point} (hu : ContDiffAt ℝ ∞ u p) (v w : Point) :
    secondForm u p v w = along v (along w u) p := by
  have h := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hd := (h.hasFDerivAt.clm_apply (hasFDerivAt_const w p (𝕜 := ℝ))).fderiv
  unfold along
  rw [hd]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  rfl

theorem expand (H : Point →L[ℝ] Point →L[ℝ] F) (v w : Point) :
    H v w = ∑ i, ∑ j, (coords v i * coords w j) • H (direction i) (direction j) := by
  conv_lhs => rw [← decompose v,← decompose w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

def transform (L : ℝ) (A : Symbol) : Symbol :=
  fun i j => ∑ a, ∑ b, A a b * (coords (slope L a) i * coords (slope L b) j)

theorem transform_smooth (L : ℝ) : ContDiff ℝ ∞ (transform L) := by
  unfold transform
  fun_prop

theorem transform_eq (H : Point →L[ℝ] Point →L[ℝ] F) (L : ℝ) (A : Symbol) :
    contract A (fun a b => H (slope L a) (slope L b)) =
      contract (transform L A) (fun i j => H (direction i) (direction j)) := by
  unfold contract transform
  simp only [expand H (slope L _) (slope L _),Finset.smul_sum,Finset.sum_smul,smul_smul]
  let Z := fun a b i j => (A a b * (coords (slope L a) i * coords (slope L b) j)) •
    H (direction i) (direction j)
  change (∑ a, ∑ b, ∑ i, ∑ j, Z a b i j) = (∑ i, ∑ j, ∑ a, ∑ b, Z a b i j)
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, Z a b i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, Z a b i j := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [show ∀ a, (∑ b, ∑ j, Z a b i j) = (∑ j, ∑ b, Z a b i j) from
        fun _ => Finset.sum_comm]
      exact Finset.sum_comm

def lapse (L : ℝ) (A : Symbol) := -transform L A 0 0

def drift (L : ℝ) (A : Symbol) : Space := fun i =>
  cross (transform L A) 0 i.succ

def sectionMatrix (L : ℝ) (A : Symbol) : Coeff := fun i j =>
  transform L A i.succ j.succ

theorem split_time (A : Symbol) (H : Slot → Slot → F)
    (hs : ∀ i j, H i j = H j i) :
    contract A H = A 0 0 • H 0 0 +
      ∑ i : Axis, (cross A 0 i.succ • H i.succ 0 +
        ∑ j : Axis, A i.succ j.succ • H i.succ j.succ) := by
  rw [contract,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have he (i : Axis) :
      (∑ j, A i.succ j • H i.succ j) =
        A i.succ 0 • H i.succ 0 + ∑ j : Axis, A i.succ j.succ • H i.succ j.succ :=
    Fin.sum_univ_succ _
  simp only [he,cross,add_smul,Finset.sum_add_distrib,show ∀ i : Axis, H 0 i.succ =
    H i.succ 0 from fun _ => hs _ _]
  abel

theorem transformed (L : ℝ) (A : Symbol) {u : Point → F} {p : Point}
    (hu : ContDiffAt ℝ ∞ u p) :
    contract A (fun i j => along (slope L i) (along (slope L j) u) p) =
      (-lapse L A) • along time (along time u) p +
      ∑ i, (drift L A i • along (step i) (along time u) p +
        ∑ j, sectionMatrix L A i j • along (step i) (along (step j) u) p) := by
  simp only [← secondForm_eq hu]
  rw [transform_eq,split_time (transform L A) (fun i j => secondForm u p (direction i) (direction j)) (fun i j =>
    (hu.isSymmSndFDerivAt (by simp)).eq _ _),lapse,neg_neg]
  rfl

theorem transform_symmetric (L : ℝ) {A : Symbol} (h : ∀ i j, A i j = A j i) :
    ∀ i j, transform L A i j = transform L A j i := by
  intro i j
  rw [transform,transform,Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    by rw [h b a,mul_comm (coords (slope L b) i)]

theorem section_symmetric (L : ℝ) {A : Symbol} (h : ∀ i j, A i j = A j i) :
    Symmetric (sectionMatrix L A) := fun i j => transform_symmetric L h i.succ j.succ

theorem slope_coords (L : ℝ) :
    coords (slope L 0) = ![1,L⁻¹,0,0] ∧ coords (slope L 1) = ![1,-L⁻¹,0,0] ∧
    coords (slope L 2) = ![0,0,L⁻¹,0] ∧ coords (slope L 3) = ![0,0,0,L⁻¹] := by
  have h₂ : slope L 2 = L⁻¹ • step 1 := slopeX L 0
  have h₃ : slope L 3 = L⁻¹ • step 2 := slopeX L 1
  rw [slopeV,slopeU,h₂,h₃]
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> cases i using Fin.cases <;>
    simp [coords,time,step]
  all_goals rename_i i; fin_cases i <;> simp

theorem lapse_eq (L : ℝ) (A : Symbol) :
    lapse L A = -(A 0 0 + cross A 1 0 + A 1 1) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := slope_coords L
  simp [lapse,cross,transform,Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  ring

theorem drift_zero (L : ℝ) (A : Symbol) :
    drift L A 0 = 2 * (A 0 0 - A 1 1) * L⁻¹ := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := slope_coords L
  simp [drift,cross,transform,Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  ring

theorem drift_angular (L : ℝ) (A : Symbol) (i : Fin 2) :
    drift L A i.succ = (shift A 0 i + shift A 1 i) * L⁻¹ := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := slope_coords L
  fin_cases i <;> simp [shift,drift,cross,transform,Fin.sum_univ_four,h₀,h₁,h₂,h₃] <;> ring

theorem section_zero (L : ℝ) (A : Symbol) :
    sectionMatrix L A 0 0 = (A 0 0 - cross A 1 0 + A 1 1) * (L^2)⁻¹ := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := slope_coords L
  simp [sectionMatrix,cross,transform,Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  ring

theorem section_cross (L : ℝ) (A : Symbol) (i : Fin 2) :
    sectionMatrix L A 0 i.succ = (A 0 i.succ.succ - A 1 i.succ.succ) * (L^2)⁻¹ := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := slope_coords L
  fin_cases i <;> simp [sectionMatrix,transform,Fin.sum_univ_four,h₀,h₁,h₂,h₃] <;> ring

theorem section_angular (L : ℝ) (A : Symbol) (i j : Fin 2) :
    sectionMatrix L A i.succ j.succ = block A i j * (L^2)⁻¹ := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := slope_coords L
  fin_cases i <;> fin_cases j <;>
    simp [sectionMatrix,block,transform,Fin.sum_univ_four,h₀,h₁,h₂,h₃] <;> left <;> ring

namespace Canonical

variable {A : Symbol} (h : Canonical A)

include h

theorem lapse_value (L : ℝ) : lapse L A = 2 := by
  rw [lapse_eq,h.uu,h.vv,h.uv]
  norm_num

theorem drift_value (L : ℝ) : drift L A = 0 := by
  funext i
  cases i using Fin.cases with
  | zero => rw [drift_zero,h.uu,h.vv]; simp
  | succ j => rw [drift_angular,h.xu,h.xv]; simp

theorem section_value (L : ℝ) : sectionMatrix L A 0 0 = 2 * (L^2)⁻¹ := by
  rw [section_zero,h.uu,h.vv,h.uv]
  ring

theorem section_mixed (L : ℝ) (i : Fin 2) : sectionMatrix L A 0 i.succ = 0 := by
  have h₀ : A 0 i.succ.succ + A i.succ.succ 0 = 0 := congrFun h.xv i
  have h₁ : A 1 i.succ.succ + A i.succ.succ 1 = 0 := congrFun h.xu i
  rw [h.symmetric _ 0] at h₀
  rw [h.symmetric _ 1] at h₁
  rw [section_cross, show A 0 i.succ.succ - A 1 i.succ.succ = 0 by linarith,zero_mul]

theorem section_quadratic (L : ℝ) (w : Space) :
    (∑ i, ∑ j, sectionMatrix L A i j * w i * w j) =
      (2*w 0^2 + ∑ i, ∑ j, block A i j * w i.succ * w j.succ) * (L^2)⁻¹ := by
  have hm (i : Fin 2) : sectionMatrix L A i.succ 0 = 0 :=
    (section_symmetric L h.symmetric _ _).trans (h.section_mixed L i)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have he (i : Fin 2) : (∑ j, sectionMatrix L A i.succ j * w i.succ * w j) =
      ∑ j : Fin 2, sectionMatrix L A i.succ j.succ * w i.succ * w j.succ := by
    rw [Fin.sum_univ_succ, hm, zero_mul, zero_mul, zero_add]
  simp only [he,h.section_mixed,zero_mul,Finset.sum_const_zero,add_zero,
    h.section_value,section_angular]
  rw [add_mul]
  congr 1
  · ring
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem section_positive {L : ℝ} (hL : 0 < L) : Positive (sectionMatrix L A) := by
  intro w hw
  rw [h.section_quadratic]
  refine mul_pos ?_ (by positivity)
  let z := fun i : Fin 2 => w i.succ
  by_cases hz : z = 0
  · have ht : w 0 ≠ 0 := by
      intro ht
      apply hw
      funext i
      cases i using Fin.cases with
      | zero => exact ht
      | succ j => exact congrFun hz j
    simp only [show ∀ i : Fin 2, w i.succ = 0 from fun i => congrFun hz i, mul_zero,
      Finset.sum_const_zero, add_zero]
    positivity
  exact add_pos_of_nonneg_of_pos (by positivity) (h.positive z hz)

end Canonical

end Chart

end

end NullPenrose.Characteristic.Goursat
