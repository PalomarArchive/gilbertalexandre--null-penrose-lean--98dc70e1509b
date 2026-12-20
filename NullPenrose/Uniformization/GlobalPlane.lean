module

public import NullPenrose.Uniformization.GlobalTriangular

/-!
# Smooth coefficients of the complex coframe equation

The two scalar functions a,b describe the positively oriented
coframe dx + (a + ib)dy. The source uses their actual derivatives
and vanishes off the support of the angular distortion.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Bornology
open CK.Chart (point point_unit den B C speed)

/-- A smooth triangular coframe that is Euclidean near infinity. -/
structure Plane (k : ℕ) where
  a : ℂ → ℝ
  b : ℂ → ℝ
  ha : ContDiff ℝ k a
  hb : ContDiff ℝ k b
  pos : ∀ z, 0 < b z
  outside : ∀ᶠ z in cobounded ℂ, a z = 0 ∧ b z = 1

def dx (f : ℂ → ℝ) (z : ℂ) := fderiv ℝ f z 1
def dy (f : ℂ → ℝ) (z : ℂ) := fderiv ℝ f z Complex.I

lemma dx_smooth {f : ℂ → ℝ} {k : ℕ} (hf : ContDiff ℝ (k+1 : ℕ) f) :
    ContDiff ℝ k (dx f) := (hf.fderiv_right (by rw [Nat.cast_succ])).clm_apply contDiff_const

lemma dx_outside {f : ℂ → ℝ} {c : ℝ} (hf : ∀ᶠ z in cobounded ℂ, f z = c) :
    ∀ᶠ z in cobounded ℂ, dx f z = 0 := by
  rw [Metric.cobounded_eq_cocompact] at hf ⊢
  obtain ⟨K,hK,he⟩ := mem_cocompact.mp hf
  refine mem_cocompact.mpr ⟨K,hK,?_⟩
  intro z hz
  have h : f =ᶠ[𝓝 z] (fun _ => c) :=
    (hK.isClosed.isOpen_compl.eventually_mem hz).mono fun _ hw => he hw
  change dx f z = 0
  rw [dx,h.fderiv_eq,fderiv_const_apply,zero_apply]


namespace Plane

variable {m : ℕ} (H : Plane m)

/-- Inverse density-normalized metric, extended by the identity. -/
def elliptic : V3 → End3 :=
  fill (ContinuousLinearMap.id ℝ V3) (fun z => triangular z (H.a z) (H.b z))

def ratio (z : ℂ) := dx H.b z / H.b z

/-- Right hand side of the first-order equation. -/
def forcing : V3 → V3 := fill 0
  (fun z => (dx H.a z - H.a z * H.ratio z) • B z + H.ratio z • C z)

lemma elliptic_point (z : ℂ) :
    H.elliptic (point z) = triangular z (H.a z) (H.b z) := fill_point _ _ _

lemma forcing_point (z : ℂ) :
    H.forcing (point z) =
      (dx H.a z - H.a z * H.ratio z) • B z + H.ratio z • C z := fill_point _ _ _

lemma elliptic_smooth : ContDiff ℝ m H.elliptic := by
  refine fill_smooth (triangle_smooth H.ha H.hb H.pos) ?_
  filter_upwards [H.outside] with z hz
  rw [hz.1,hz.2,triangular_id]

lemma elliptic_pos (x : V3) (hx : x ⬝ᵥ x = 1) (u : V3) (hu : u ≠ 0) :
    0 < H.elliptic x u ⬝ᵥ u := by
  by_cases he : x = pt north
  · rw [he,elliptic,fill_north,ContinuousLinearMap.id_apply]
    exact lt_of_not_ge fun h => hu (eq_zero_of_dot_self_le h)
  rw [← point_label hx ((away_iff hx).mpr he),elliptic_point]
  exact triangular_pos _ _ (H.pos _) _ hu

lemma forcing_smooth {k : ℕ} (D : Plane (k+1)) : ContDiff ℝ k D.forcing := by
  have h₁ : ContDiff ℝ k D.ratio := (dx_smooth D.hb).div
    (D.hb.of_le (by rw [Nat.cast_succ]; simp)) (fun z => (D.pos z).ne')
  have h₂ := (dx_smooth D.ha).sub
    ((D.ha.of_le (by rw [Nat.cast_succ]; simp)).mul h₁)
  refine fill_smooth ((h₂.smul (b_smooth.of_le (by simp))).add
    (h₁.smul (c_smooth.of_le (by simp)))) ?_
  filter_upwards [dx_outside (D.outside.mono fun _ h => h.1),
    dx_outside (D.outside.mono fun _ h => h.2)] with z hz hw
  simp [ratio,hz,hw]

end Plane

end

end NullPenrose.Uniformization.Global
