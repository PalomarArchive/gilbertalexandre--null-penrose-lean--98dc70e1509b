module

public import NullPenrose.Restart.CornerSymbol
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Reduction of wave perturbations to a symmetrizable first-order system
-/

@[expose] public section

namespace NullPenrose.Characteristic.Quasilinear.Wave

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A normalized equation for the perturbation about a background solution.
B multiplies the mixed derivatives, C the spatial second derivatives, and
R depends on the full first jet and an independently prescribed source. -/
structure Equation (F V : Type) where
  B : Point × F → Space
  C : Point × F → Coeff
  R : Point × Bundle F × V → F

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Equation

structure Hyperbolic (Q : Equation F V) (a b ρ : ℝ) : Prop where
  time : a < b
  radius : 0 < ρ
  B : PeriodicField Q.B
  C : PeriodicField Q.C
  R : PeriodicField Q.R
  zero : ∀ p : Point, p.1 ∈ Icc a b → Q.R (p,0,0) = 0
  symmetric : ∀ p : Point, p.1 ∈ Icc a b → ∀ y, ‖y‖ ≤ ρ → Symmetric (Q.C (p,y))
  positive : ∀ p : Point, p.1 ∈ Icc a b → ∀ y, ‖y‖ ≤ ρ → Positive (Q.C (p,y))

variable (Q : Equation F V)

def matrix (i : Axis) (z : Point × Bundle F) : Bundle F →L[ℝ] Bundle F :=
  symbol F (Q.B (z.1,z.2.1)) (Q.C (z.1,z.2.1)) i

def source (z : Point × Bundle F × V) : Bundle F :=
  (z.2.1.2.1, Q.R z, 0)

def weight [FiniteDimensional ℝ F] (z : Point × Bundle F) : Bilinear (Bundle F) :=
  energy (Q.C (z.1,z.2.1))

theorem symmetric_system [FiniteDimensional ℝ F] {a b ρ : ℝ}
    (h : Q.Hyperbolic a b ρ) : System Q.matrix Q.source Q.weight a b ρ := by
  have hc : ContDiff ℝ ∞ (fun z : Point × Bundle F => (z.1,z.2.1)) := by fun_prop
  have hb := h.B.smooth.comp hc
  have hd := h.C.smooth.comp hc
  have hr := h.R.smooth
  refine ⟨h.time,h.radius,fun i => ⟨symbol_smooth F hb hd i,?_⟩,⟨?_,?_⟩,
    ⟨energy_smooth.comp hd,?_⟩,?_,?_,?_,?_⟩
  · intro p z y
    simp only [matrix,h.B.periodic,h.C.periodic]
  · unfold source
    fun_prop
  · intro p z y
    simp only [source,h.R.periodic]
  · intro p z y
    simp only [weight,h.C.periodic]
  · intro p hp
    simp [source,h.zero p hp]
  · intro p hp y hy
    exact energy_symm (h.symmetric p hp y.1 ((norm_fst_le y).trans hy))
  · intro p hp y hy x hx
    exact energy_pos (h.positive p hp y.1 ((norm_fst_le y).trans hy)) hx
  · intro p _ y _ i
    exact energy_principal _ _ i

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Coordinate identities of the first-order system before identifying
the auxiliary components with differentiated solutions. -/
theorem entries (p : Point) (y yt : Bundle F) (yx : Axis → Bundle F) (z : V)
    (he : yt = (∑ i, Q.matrix i (p,y) (yx i)) + Q.source (p,y,z)) :
    yt.1 = y.2.1 ∧
    yt.2.1 = (∑ i, (Q.B (p,y.1) i • (yx i).2.1 +
        ∑ j, Q.C (p,y.1) i j • (yx i).2.2 j)) + Q.R (p,y,z) ∧
    ∀ i, yt.2.2 i = (yx i).2.1 := by
  refine ⟨?_,?_,fun j => ?_⟩
  · have h := congrArg (value (F := F)) he
    rw [map_add,map_sum] at h
    simp only [matrix,symbol_apply] at h
    simpa [value,source] using h
  · have h := congrArg (speed (F := F)) he
    rw [map_add,map_sum] at h
    simp only [matrix,symbol_apply] at h
    exact h
  · have h := congrArg (spatial (F := F) j) he
    rw [map_add,map_sum] at h
    simp only [matrix,symbol_apply] at h
    simpa [spatial,source] using h

end Equation

def time : Point := (1,0)

def along (v : Point) (f : Point → F) (p : Point) := fderiv ℝ f p v

def firstJet (f : Point → F) (p : Point) : Bundle F :=
  (f p, along time f p, fun i => along (step i) f p)

def region (a b : ℝ) := Ioo a b ×ˢ (univ : Set Space)

theorem region_open (a b : ℝ) : IsOpen (region a b) := isOpen_Ioo.prod isOpen_univ

theorem along_congr {f g : Point → F} {p : Point} (h : f =ᶠ[𝓝 p] g) (v : Point) :
    along v f p = along v g p := by
  rw [along,along,h.fderiv_eq]

theorem along_linear {f : Point → E} {p : Point} (hf : DifferentiableAt ℝ f p)
    (L : E →L[ℝ] F) (v : Point) :
    along v (fun q => L (f q)) p = L (along v f p) := by
  unfold along
  rw [show fderiv ℝ (fun q => L (f q)) p = L.comp (fderiv ℝ f p) from
    (L.hasFDerivAt.comp p hf.hasFDerivAt).fderiv]
  rfl

theorem along_comm {f : Point → F} {p : Point} (hf : ContDiffAt ℝ ∞ f p) (v w : Point) :
    along v (along w f) p = along w (along v f) p := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hd (u : Point) :=
    (h.hasFDerivAt.clm_apply (hasFDerivAt_const u p (𝕜 := ℝ))).fderiv
  unfold along
  rw [hd,hd]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

theorem along_smooth {f : Point → F} {p : Point} (hf : ContDiffAt ℝ ∞ f p) (v : Point) :
    ContDiffAt ℝ ∞ (along v f) p :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem time_deriv {f : Point → F} {p : Point} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (t,p.2)) (along time f p) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))

theorem firstJet_smooth {f : Point → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (firstJet f) := by
  have hd (v : Point) : ContDiff ℝ ∞ (along v f) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact hf.prodMk ((hd time).prodMk (contDiff_pi.mpr fun i => hd _))

theorem time_constant {a b : ℝ} {f : Point → F}
    (hf : ∀ p ∈ region a b, ContDiffAt ℝ ∞ f p)
    (hz : ∀ p ∈ region a b, along time f p = 0)
    {r s : ℝ} (hr : r ∈ Ioo a b) (hs : s ∈ Ioo a b) (x : Space) :
    f (r,x) = f (s,x) := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun u => f (u,x)) 0 t := by
    have h := time_deriv ((hf (t,x) ⟨ht,mem_univ _⟩).differentiableAt (by simp))
    rw [hz (t,x) ⟨ht,mem_univ _⟩] at h
    exact h
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (f := fun u => f (u,x))
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_ hr hs
  intro t ht
  rw [fderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht), (hd t ht).hasFDerivAt.fderiv]
  ext
  simp

end

end NullPenrose.Characteristic.Quasilinear.Wave
