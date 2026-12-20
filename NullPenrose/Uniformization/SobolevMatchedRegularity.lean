module

public import NullPenrose.Uniformization.SobolevWeakTransport

/-!
# Regularity of the matched Sobolev sky

The weak connection law has a continuous right hand side. Spherical
regularization gives a classical derivative. The connection law then
improves the angular frame to C², and the angular map to C³. This
avoids any extra regularity hypothesis on the selected uniformization.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


open Sobolev.ContinuousGradient

lemma radial_contDiffOn (k : ℕ) : ContDiffOn ℝ k CK.radial shell := by
  intro v hv
  exact ((ofLpL.contDiff.contDiffAt.comp _ ((contDiffAt_nrmE
    (n := (k:ℕ∞)) (shell_ne hv)).comp _ lift.contDiff.contDiffAt)).congr_of_eventuallyEq
      (radial_near (shell_ne hv))).contDiffWithinAt

lemma upgrade {p : Ex} {f : ScalarAt p} {D : Idx → SF} (k : ℕ)
    (hd : ∀ᵐ x ∂skyMeasure, ∀ i, Sobolev.weakGrad p f x i = D i x)
    (hc : ∀ i, ContDiffOn ℝ k (D i ∘ pole) shell) :
    ContDiffOn ℝ (k+1 : ℕ) (Sobolev.values f ∘ pole) shell := by
  have hr : ContDiffOn ℝ k (fun v => row D (pole v)) shell :=
    ContDiffOn.sum fun i _ => (hc i).smul contDiffOn_const
  have hn := radial_contDiffOn (k+1)
  rw [Nat.cast_succ] at hn ⊢
  rw [contDiffOn_succ_iff_fderiv_of_isOpen shell_open]
  refine ⟨fun _ hv => (differentiable hd hv).differentiableAt.differentiableWithinAt,
    fun h0 => absurd h0 (by simp), ?_⟩
  exact (hr.clm_comp (hn.fderiv_of_isOpen shell_open le_rfl)).congr
    fun _ hv => (differentiable hd hv).fderiv

lemma continuous_dot {u v : Sph → V3} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => u x ⬝ᵥ v x) := by
  simp only [dotProduct]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv)

lemma contDiffOn_dot {u v : V3 → V3} (hu : ContDiffOn ℝ 1 u shell)
    (hv : ContDiffOn ℝ 1 v shell) : ContDiffOn ℝ 1 (fun x => u x ⬝ᵥ v x) shell := by
  simp only [dotProduct]
  exact ContDiffOn.sum fun i _ => ((coord i).contDiff.comp_contDiffOn hu).mul
    ((coord i).contDiff.comp_contDiffOn hv)

namespace SkyChart

variable {p : Ex} (C : SkyChart p)

lemma rhs_cont (i j : Idx) : Continuous (C.rhs i j) := by
  have ht : Continuous (C.transport i j) :=
    (continuous_finsetSum _ fun l _ => (C.Γ_cont l i j).smul (C.U_cont l)).sub
      (((coord j).continuous.comp continuous_pt).smul (C.U_cont i))
  have hc : Continuous (C.correction i j) :=
    (((continuous_dot (C.U_cont i) (C.U_cont j)).smul (C.H_cont.sub C.y_cont)).sub
      ((continuous_dot C.H_cont (C.U_cont i)).smul (C.U_cont j))).sub
      ((continuous_dot C.H_cont (C.U_cont j)).smul (C.U_cont i))
  exact ht.add hc

def rhsRow (j k i : Idx) : SF :=
  ⟨fun x => C.rhs i j x k, (coord k).continuous.comp (C.rhs_cont i j)⟩

lemma rhs_row (j k : Idx) :
    ∀ᵐ x ∂skyMeasure, ∀ i, Sobolev.weakGrad p (C.coordU j k) x i = C.rhsRow j k i x :=
  C.weak_connection.mono fun _ hx i => congrFun (hx i j) k

def frame (i : Idx) := C.U i ∘ pole

lemma frame_pt (i : Idx) (x : Sph) : C.frame i (pt x) = C.U i x := by
  rw [frame,Function.comp_apply,pole_pt]

lemma frame_c1 (i : Idx) : ContDiffOn ℝ 1 (C.frame i) shell :=
  contDiffOn_pi.mpr fun k => (classical (C.rhs_row i k)).1

lemma frame_diff (i : Idx) (x : Sph) : DifferentiableAt ℝ (C.frame i) (pt x) :=
  ((C.frame_c1 i).contDiffAt (shell_open.mem_nhds (shell_pt x))).differentiableAt one_ne_zero

lemma frame_deriv (x : Sph) (i j : Idx) :
    fderiv ℝ (C.frame j) (pt x) (basis i) = C.rhs i j x := by
  funext k
  rw [← coord_der (C.frame_diff j x)]
  exact (classical (C.rhs_row j k)).2 x i

lemma y_c1 : ContDiffOn ℝ 1 (C.y ∘ pole) shell := by
  have he : C.y ∘ pole = C.F ∘ CK.radial := funext fun v => (C.F_eq (pole v)).symm
  rw [he]
  exact C.F_smooth.comp_contDiffOn (radial_contDiffOn 1)

lemma H_c1 : ContDiffOn ℝ 1 (C.H ∘ pole) shell := C.M.cH.comp_contDiffOn C.y_c1

lemma Γ_c1 (l i j : Idx) : ContDiffOn ℝ 1 (C.Γ l i j ∘ pole) shell := by
  let s := Sobolev.scale p
  exact ((C.extendsMetric.sub extends_sphere).gamma_cont l i j).comp_contDiffOn
    (radial_contDiffOn 1)

lemma rhs_c1 (i j : Idx) : ContDiffOn ℝ 1 (C.rhs i j ∘ pole) shell := by
  have ht : ContDiffOn ℝ 1 (C.transport i j ∘ pole) shell :=
    (ContDiffOn.sum fun l _ => (C.Γ_c1 l i j).smul (C.frame_c1 l)).sub
      (((coord j).contDiff.comp_contDiffOn (radial_contDiffOn 1)).smul (C.frame_c1 i))
  have hc : ContDiffOn ℝ 1 (C.correction i j ∘ pole) shell :=
    (((contDiffOn_dot (C.frame_c1 i) (C.frame_c1 j)).smul (C.H_c1.sub C.y_c1)).sub
      ((contDiffOn_dot C.H_c1 (C.frame_c1 i)).smul (C.frame_c1 j))).sub
      ((contDiffOn_dot C.H_c1 (C.frame_c1 j)).smul (C.frame_c1 i))
  exact ht.add hc

theorem frame_c2 (j : Idx) : ContDiffOn ℝ 2 (C.frame j) shell := by
  refine contDiffOn_pi.mpr fun k => ?_
  exact upgrade 1 (C.rhs_row j k) fun i => (coord k).contDiff.comp_contDiffOn (C.rhs_c1 i j)

def angularMap := C.y ∘ pole

lemma angularMap_pt (x : Sph) : C.angularMap (pt x) = C.y x := by
  rw [angularMap,Function.comp_apply,pole_pt]

lemma angularMap_deriv (x : Sph) :
    fderiv ℝ C.angularMap (pt x) = C.push x := by
  have he : C.angularMap = C.F ∘ CK.radial := funext fun v => (C.F_eq (pole v)).symm
  rw [he, fderiv_comp _ (C.F_smooth.differentiable one_ne_zero _)
    ((CK.radial_smooth (shell_ne (shell_pt x))).differentiableAt one_ne_zero),
    radial_pt, fderiv_radial_pt]
  rfl

/-- The selected W²,p isometry has a C³ ambient representative. -/
theorem angularMap_c3 : ContDiffOn ℝ 3 C.angularMap shell := by
  refine contDiffOn_pi.mpr fun k => ?_
  have he : (fun v => C.angularMap v k) = Sobolev.values (C.coordF k) ∘ pole :=
    funext fun v => (C.coordF_eq k (pole v)).symm
  rw [he]
  exact upgrade 2 (f := C.coordF k) (D := fun i => Sobolev.values (C.coordU i k))
    (C.grad_F.mono fun _ hx i => hx i k) fun i =>
    (coord k).contDiff.comp_contDiffOn (C.frame_c2 i)

end SkyChart

end

end NullPenrose.Uniformization.Bondi.Luminosity
