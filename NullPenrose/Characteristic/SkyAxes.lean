module

public import NullPenrose.Characteristic.SkyLift

/-!
# Transport of the polar axes

The lifted frame is orientation preserving by continuity in rapidity.
Only a pointwise choice of the new polar angle is needed.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

open Boost

namespace Lift

lemma sign_cont {G : ℝ → ℝ} (hG : Continuous G) (h₀ : G 0 = 1) (h : ∀ t, G t * G t = 1)
    (t : ℝ) : G t = 1 := by
  have h₁ := h t
  have h₂ : G t = 1 ∨ G t = -1 := by
    rw [← sub_eq_zero, ← sq, ← one_pow 2, sq_sub_sq, mul_eq_zero] at h₁
    exact h₁.symm.imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases h₂ with ht|ht
  · exact ht
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hG (show (0:ℝ) ∈ Icc (G t) (G 0) by
    rw [ht, h₀]; constructor <;> norm_num)
  have hh := h s
  rw [hs] at hh
  norm_num at hh

lemma frame {v u w x : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) (h : Frame u w x) :
    Frame (U v t x u) (U v t x w) (act v t x) := by
  have F (s : ℝ) : Frame (U v s x u) (U v s x w) (U v s x u ⨯₃ U v s x w) :=
    ⟨(orthogonal hv s h.hxx u u).trans h.hu, (orthogonal hv s h.hxx w w).trans h.hv,
      (orthogonal hv s h.hxx u w).trans h.huv, rfl⟩
  let G := fun s => U v s x x ⬝ᵥ (U v s x u ⨯₃ U v s x w)
  have hG : Continuous G := by
    have hu := U_cont v x u
    have hw := U_cont v x w
    have hx := U_cont v x x
    simp only [G, dot3, cross_apply]
    fun_prop
  have h₀ : G 0 = 1 := by simp [G, zero, h.hx, h.hxx]
  have hg (s : ℝ) : G s * G s = 1 := by
    have hh := (F s).dot_eq (U v s x x) (U v s x x)
    rw [orthogonal hv s h.hxx, orthogonal hv s h.hxx, orthogonal hv s h.hxx, h.hxx,
      dotProduct_comm x, dotProduct_comm x, h.hux, h.hvx] at hh
    simpa [G] using hh.symm
  have hpos := sign_cont hG h₀ hg t
  have hy := (F t).decomp (U v t x x)
  rw [orthogonal hv t h.hxx, orthogonal hv t h.hxx, dotProduct_comm x, dotProduct_comm x,
    h.hux, h.hvx, show U v t x x ⬝ᵥ (U v t x u ⨯₃ U v t x w) = 1 from hpos,
    zero_smul, zero_smul, one_smul, zero_add, zero_add, normal hv t h.hxx] at hy
  exact ⟨(F t).hu, (F t).hv, (F t).huv, hy.symm⟩

lemma angle_cs {c s : ℝ} (h : c^2+s^2=1) :
    ∃ a : ℝ, cos a = c ∧ sin a = s := by
  let z : ℂ := ⟨c,s⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, ← sq, h]
  refine ⟨z.arg, ?_, ?_⟩
  · simpa [hz, z] using Complex.norm_mul_cos_arg z
  · simpa [hz, z] using Complex.norm_mul_sin_arg z

lemma second {u w x : V3} (h : Frame u w x) : x ⨯₃ u = w := by
  rw [← h.hx, cross_cross_eq_smul_sub_smul, h.hu, dotProduct_comm w u, h.huv,
    one_smul, zero_smul, sub_zero]

lemma align {E F : Fin 2 → V3} {x : V3} (hE : Frame (E 0) (E 1) x)
    (hF : Frame (F 0) (F 1) x) : ∃ a : ℝ, F = Turn.basis a E := by
  have h := hE.dot_eq (F 0) (F 0)
  rw [hF.hu, hF.hux, zero_mul, add_zero, ← sq, ← sq] at h
  obtain ⟨a, hc, hs⟩ := angle_cs h.symm
  have h₀ : F 0 = Turn.basis a E 0 := by
    simpa [Turn.basis, hc, hs, hF.hux] using hE.decomp (F 0)
  have h₁ := second (Turn.basis_frame a hE)
  refine ⟨a, funext fun i => ?_⟩
  fin_cases i
  · exact h₀
  · rw [← h₀, second hF] at h₁
    exact h₁

end Lift

/-- A fixed Lorentz observer. The rapidity may have either sign. -/
structure Observer where
  v : V3
  t : ℝ
  unit : v ⬝ᵥ v = 1

namespace Observer

variable (O : Observer)

def f := fac O.v O.t
def b := drift O.v O.t
def y := act O.v O.t
def x := act O.v (-O.t)
def U := Lift.U O.v O.t

lemma yp {u : V3} (hu : u ⬝ᵥ u = 1) : O.y u ⬝ᵥ O.y u = 1 := act_unit O.unit O.t hu
lemma xp {u : V3} (hu : u ⬝ᵥ u = 1) : O.x u ⬝ᵥ O.x u = 1 := act_unit O.unit _ hu
lemma yx {u : V3} (hu : u ⬝ᵥ u = 1) : O.y (O.x u) = u := by
  simpa only [neg_neg,x,y] using act_inverse O.unit (-O.t) hu
lemma xy {u : V3} (hu : u ⬝ᵥ u = 1) : O.x (O.y u) = u := act_inverse O.unit _ hu
lemma fpos (u : V3) : 0 < O.f u := fac_pos _ _ _
lemma btan {u : V3} (hu : u ⬝ᵥ u = 1) : O.b u ⬝ᵥ u = 0 := drift_tangent _ _ _ hu

def n (ω : ℝ × ℝ) := nVec ω.1 ω.2
lemma n_unit (ω : ℝ × ℝ) : n ω ⬝ᵥ n ω = 1 := nVec_unit _ _

lemma aligned (η : ℝ × ℝ) : ∃ (ω : ℝ × ℝ) (a : ℝ),
    O.x (n η) = n ω ∧ ∀ i, axes η i = O.U (n ω) (Turn.basis a (axes ω) i) := by
  obtain ⟨ω, _, hω⟩ := ShearedComplete.exists_skyDomain_nVec (O.xp (n_unit η))
  have he : O.x (n η) = n ω := hω.symm
  have ha : O.y (n ω) = n η := by rw [← he, O.yx (n_unit η)]
  have h := Lift.frame O.unit O.t (axes_frame ω)
  change Frame (O.U (n ω) (axes ω 0)) (O.U (n ω) (axes ω 1)) (O.y (n ω)) at h
  rw [ha] at h
  obtain ⟨a, h'⟩ := Lift.align (E := fun i => O.U (n ω) (axes ω i)) h (axes_frame η)
  refine ⟨ω,a,he,fun i => ?_⟩
  rw [h']
  fin_cases i <;> simp [Turn.basis]

def source (η : ℝ × ℝ) := (O.aligned η).choose

def angle (η : ℝ × ℝ) := (O.aligned η).choose_spec.choose

lemma x_eq (η : ℝ × ℝ) : O.x (n η) = n (O.source η) :=
  (O.aligned η).choose_spec.choose_spec.1

lemma y_eq (η : ℝ × ℝ) : O.y (n (O.source η)) = n η := by
  rw [← O.x_eq, O.yx (n_unit _)]

lemma axes_eq (η : ℝ × ℝ) (i : Fin 2) :
    axes η i = O.U (n (O.source η)) (Turn.basis (O.angle η) (axes (O.source η)) i) :=
  (O.aligned η).choose_spec.choose_spec.2 i

end Observer

end

end NullPenrose.ShearedFit
