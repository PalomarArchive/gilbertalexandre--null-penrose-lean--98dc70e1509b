module

public import NullPenrose.Restart.CornerActualCongrFrame

/-!
# Smooth opposite null normals along the transverse geodesics
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Chart.TransverseFamily

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Reduction Quasilinear Quasilinear.Wave
open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat pair)
open Matrix
open scoped Matrix.Norms.Operator

variable {g : Spacetime → Mat} {Γ V : ℝ × Plane → Spacetime}
    {X N T : Plane → Spacetime} {q : ℝ × Plane}
    {D : Set Spacetime} {K K₀ : Set Plane} {ε : ℝ}

namespace Normal

def matrix (g : Spacetime → Mat) (Γ V : ℝ × Plane → Spacetime) (T : Plane → Spacetime)
    (q : ℝ × Plane) := dual (g (Γ q)) (V q) (T q.2) (screenMap Γ q)

def field (g : Spacetime → Mat) (Γ V : ℝ × Plane → Spacetime) (T : Plane → Spacetime)
    (q : ℝ × Plane) := opposite (g (Γ q)) (V q) (T q.2) (screenMap Γ q)

private theorem matrix_of {a : ℝ × Plane → Mat}
    (ha : ∀ i j, ContDiffAt ℝ ∞ (fun p => a p i j) q) :
    ContDiffAt ℝ ∞ a q := by
  let f : (Index → Spacetime) →ₗ[ℝ] Mat := {
    toFun := fun b => Matrix.of b
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hd : ContDiffAt ℝ ∞ (fun p i j => a p i j) q :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (ha i)
  exact f.toContinuousLinearMap.contDiff.contDiffAt.comp q hd

theorem matrix_smooth (hg : Gauge.SmoothAt g (Γ q)) (hΓ : ContDiffAt ℝ ∞ Γ q)
    (hV : ContDiffAt ℝ ∞ V q) (hT : ContDiffAt ℝ ∞ T q.2) :
    ContDiffAt ℝ ∞ (matrix g Γ V T) q := by
  have hG : ContDiffAt ℝ ∞ (fun z => g (Γ z)) q :=
    matrix_of fun i j => (hg i j).comp (g := fun p => g p i j) q hΓ
  have hR : ContDiffAt ℝ ∞ (fun z => (frame (V z) (T z.2) (screenMap Γ z))ᵀ) q := by
    have hA (x : Plane) : ContDiffAt ℝ ∞ (fun z => screenMap Γ z x) q :=
      (hΓ.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := ((0:ℝ),x)))
    apply matrix_of
    intro i j
    simp only [frame,transpose_transpose,Matrix.of_apply]
    fin_cases i
    · exact contDiffAt_pi.mp hV j
    · exact contDiffAt_pi.mp (hT.comp q contDiffAt_snd) j
    · exact contDiffAt_pi.mp (hA _) j
    · exact contDiffAt_pi.mp (hA _) j
  exact hR.mul hG

theorem field_smooth (hg : Gauge.SmoothAt g (Γ q)) (hΓ : ContDiffAt ℝ ∞ Γ q)
    (hV : ContDiffAt ℝ ∞ V q) (hT : ContDiffAt ℝ ∞ T q.2)
    (hu : IsUnit (matrix g Γ V T q)) : ContDiffAt ℝ ∞ (field g Γ V T) q := by
  have hi : ContDiffAt ℝ ∞ Ring.inverse (matrix g Γ V T q) :=
    contDiffAt_ringInverse ℝ hu.unit
  let mul : Mat →ₗ[ℝ] Spacetime := {
    toFun := fun A => A *ᵥ ![-1,0,0,0]
    map_add' := fun _ _ => add_mulVec _ _ _
    map_smul' := fun _ _ => smul_mulVec _ _ _ }
  let w := fun z => auxiliary (g (Γ z)) (V z) (T z.2) (screenMap Γ z)
  have hw : ContDiffAt ℝ ∞ w q := by
    change ContDiffAt ℝ ∞ (fun z => (matrix g Γ V T z)⁻¹ *ᵥ ![-1,0,0,0]) q
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact mul.toContinuousLinearMap.contDiff.contDiffAt.comp q
      (hi.comp q (matrix_smooth hg hΓ hV hT))
  have hp : ContDiffAt ℝ ∞ (fun z => pair (g (Γ z)) (w z) (w z)) q := by
    simp only [RadialChart.pair,mulVec,dotProduct]
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hw i).mul
      (ContDiffAt.sum fun j _ => ((hg i j).comp
        (g := fun p => g p i j) q hΓ).mul (contDiffAt_pi.mp hw j))
  exact hw.add ((hp.div_const 2).smul hV)

theorem uniform_time {a : ℝ × Plane → Mat}
    (he : 0 < ε) (hk : IsCompact K)
    (ha : ∀ x ∈ K, ContinuousAt a (0,x)) (hu : ∀ x ∈ K, IsUnit (a (0,x))) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ K, IsUnit (a (t,x)) := by
  let U := {q | IsUnit (a q)}
  have h : ({0} : Set ℝ) ×ˢ K ⊆ interior U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr ((ha x hx).preimage_mem_nhds
      (Units.isOpen.mem_nhds (hu x hx)))
  obtain ⟨I,W,hi,_,h₀,h₁,hw⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior h
  obtain ⟨r,hr,hι⟩ := Metric.mem_nhds_iff.mp (hi.mem_nhds (h₀ rfl))
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min he hr)
  refine ⟨δ,hδ,(lt_min_iff.mp hδ').1,fun t ht x hx => ?_⟩
  have ht' : t ∈ I := hι (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_lt.mpr ht).trans (lt_min_iff.mp hδ').2)
  exact interior_subset (hw (show (t,x) ∈ I ×ˢ W from ⟨ht',h₁ hx⟩))


end Normal

namespace Family

variable (h : Family g D X N K₀ Γ V ε)
include h

theorem initial_screen (he : 0 < ε) {x : Plane} (hx : x ∈ interior K₀) :
    screenMap Γ (0,x) = fderiv ℝ X x := by
  have hm : ContDiffAt ℝ ∞ Γ (0,x) :=
    h.smooth 0 ⟨neg_lt_zero.mpr he,he⟩ x (interior_subset hx)
  have hh : (fun y => Γ (0,y)) =ᶠ[𝓝 x] X := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact h.initial y hy
  apply ContinuousLinearMap.ext
  intro w
  rw [← hh.fderiv_eq]
  exact initial_deriv (X := fun y => Γ (0,y)) hm (fun _ => rfl) w

theorem normalize_initial (he : 0 < ε) {x : Plane} (hx : x ∈ K₀) :
    pair (g (X x)) (N x) (N x) = 0 := by
  have hn := h.null 0 ⟨neg_lt_zero.mpr he,he⟩ x hx
  rwa [h.initial x hx,h.velocity x hx] at hn

/-- A smooth normalized null direction on the other side of each
screen.  The auxiliary choice of a transverse field disappears from
the answer by pointwise uniqueness. -/
theorem opposite (hD : IsOpen D) (hg : ∀ p ∈ D, Gauge.SmoothAt g p)
    (hs : ∀ p ∈ D, (g p)ᵀ = g p) (hu : ∀ p ∈ D, IsUnit (g p))
    (hk : IsCompact K) (hK : K ⊆ interior K₀) (he : 0 < ε)
    (hT : ∀ x ∈ K, ContDiffAt ℝ ∞ T x)
    (h₀ : ∀ x ∈ K, pair (g (X x)) (T x) (T x) = 0)
    (h₁ : ∀ x ∈ K, pair (g (X x)) (T x) (N x) = -1)
    (ht : ∀ x ∈ K, ∀ w, pair (g (X x)) (T x) (fderiv ℝ X x w) = 0)
    (hn : ∀ x ∈ K, ∀ w, pair (g (X x)) (N x) (fderiv ℝ X x w) = 0)
    (hi : ∀ x ∈ K, Injective (fderiv ℝ X x)) :
    ∃ L : ℝ × Plane → Spacetime, ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ Opposite g Γ V T K L δ := by
  have hzero : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr he,he⟩
  have hk' : K ⊆ K₀ := hK.trans interior_subset
  have hxD (x : Plane) (hx : x ∈ K) : X x ∈ D := by
    rw [← h.initial x (hk' hx)]
    exact h.mem _ hzero _ (hk' hx)
  have hI (x : Plane) (hx : x ∈ K) :
      IsOpposite (g (X x)) (N x) (fderiv ℝ X x) (T x) := ⟨h₀ x hx,h₁ x hx,ht x hx⟩
  have hunit (x : Plane) (hx : x ∈ K) : IsUnit (Normal.matrix g Γ V T (0,x)) := by
    rw [Normal.matrix,h.initial x (hk' hx),h.velocity x (hk' hx),h.initial_screen he (hK hx)]
    exact Normal.dual_unit (hs _ (hxD x hx)) (hu _ (hxD x hx))
      (h.normalize_initial he (hk' hx)) (hn x hx) (hI x hx) (hi x hx)
  have hcont (x : Plane) (hx : x ∈ K) : ContinuousAt (Normal.matrix g Γ V T) (0,x) :=
    (Normal.matrix_smooth (hg _ (h.mem 0 hzero x (hk' hx)))
      (h.smooth 0 hzero x (hk' hx)) (h.regular 0 hzero x (hk' hx)) (hT x hx)).continuousAt
  obtain ⟨δ,hδ,hδ',hu'⟩ := Normal.uniform_time he hk hcont hunit
  have hsub : Ioo (-δ) δ ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hδ'.le) hδ'.le
  have hsymm (p : Spacetime) (hp : p ∈ D) : (g p)ᵀ = g p :=
    (Gauge.regular_at (hg p hp) (by
      filter_upwards [hD.mem_nhds hp] with z hz
      exact hs z hz) (hu p hp)).metricNear.symm_at
  have hort (t : ℝ) (ht : t ∈ Ioo (-ε) ε) (x : Plane) (hx : x ∈ K) (w : Plane) :
      pair (g (Γ (t,x))) (V (t,x)) (screenMap Γ (t,x) w) = 0 :=
    (h.angular t ht x (hk' hx) w).trans (hn x hx w)
  let L := Normal.field g Γ V T
  have hL (t : ℝ) (ht : t ∈ Ioo (-δ) δ) (x : Plane) (hx : x ∈ K) :
      IsOpposite (g (Γ (t,x))) (V (t,x)) (screenMap Γ (t,x)) (L (t,x)) :=
    Normal.normal (hsymm _ (h.mem _ (hsub ht) _ (hk' hx))) (hu' _ ht _ hx)
      (h.null _ (hsub ht) _ (hk' hx)) (hort _ (hsub ht) _ hx)
  have huniq (t : ℝ) (ht : t ∈ Ioo (-δ) δ) (x : Plane) (hx : x ∈ K) (l : Spacetime)
      (hl : IsOpposite (g (Γ (t,x))) (V (t,x)) (screenMap Γ (t,x)) l) : l = L (t,x) :=
    Normal.unique (hsymm _ (h.mem _ (hsub ht) _ (hk' hx))) (hu' _ ht _ hx)
      (h.null _ (hsub ht) _ (hk' hx)) (hort _ (hsub ht) _ hx) hl (hL t ht x hx)
  refine ⟨L,δ,hδ,hδ',?_,?_,hL,huniq⟩
  · intro x hx
    apply Eq.symm
    apply huniq _ ⟨neg_lt_zero.mpr hδ,hδ⟩ x hx
    rw [h.initial x (hk' hx),h.velocity x (hk' hx),h.initial_screen he (hK hx)]
    exact hI x hx
  intro t ht x hx
  exact Normal.field_smooth (hg _ (h.mem t (hsub ht) x (hk' hx)))
    (h.smooth t (hsub ht) x (hk' hx)) (h.regular t (hsub ht) x (hk' hx))
    (hT x hx) (hu' t ht x hx)

end Family

end

end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
