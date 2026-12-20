module

public import NullPenrose.Uniformization.GlobalElliptic
public import NullPenrose.Characteristic.SkyFields
public import NullPenrose.Uniformization.RadialJets

/-!
# Smooth spherical gradients and exact one-forms

The trial space for the coefficient-dependent equation is the L²
closure of gradients of smooth real functions. It is stable under
the full group of angular label rotations.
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



open NullPenrose.Characteristic (grad grad_dot contDiff_grad)

def slope (φ : Smooth) (x : V3) := project x (grad φ.val x)

lemma slope_dot (φ : Smooth) (x v : V3) :
    slope φ x ⬝ᵥ v = fderiv ℝ φ.val x (project x v) := by
  rw [slope,project_symm,dotProduct_comm,grad_dot]

lemma slope_tangent (φ : Smooth) (x : Sph) : slope φ (pt x) ⬝ᵥ pt x = 0 := by
  rw [slope_dot,project_self,map_zero]

lemma slope_cont (φ : Smooth) : Continuous (slope φ) := by
  have hh := (contDiff_grad (f := φ.val) (φ.smooth.of_le (by simp))).continuous
  exact hh.sub ((continuous_id.dotProduct hh).smul continuous_id)

def exactForm (φ : Smooth) : Vec := sampled (slope φ) (slope_cont φ) identity.R

lemma exactForm_apply (φ : Smooth) :
    ∀ᵐ x ∂skyMeasure, exactForm φ x = CK.lift (slope φ (pt x)) :=
  sampled_apply (slope_cont φ) _

def rotateTest (φ : Smooth) (T : SkyRot) : Smooth :=
  ⟨φ.val ∘ T.R, φ.smooth.comp T.R.contDiff⟩

lemma rotate_slope (φ : Smooth) (T : SkyRot) (x : Sph) :
    T.Rinv (slope φ (T.R (pt x))) = slope (rotateTest φ T) (pt x) := by
  have he (v : V3) : T.Rinv (slope φ (T.R (pt x))) ⬝ᵥ v =
      slope (rotateTest φ T) (pt x) ⬝ᵥ v := by
    rw [adjoint,slope_dot,slope_dot,rotateTest,
      fderiv_comp _ (φ.c1.differentiable one_ne_zero _) T.R.differentiableAt, T.R.fderiv,
      ContinuousLinearMap.comp_apply,project_apply,project_apply,T.hdot,map_sub T.R,map_smul T.R]
  ext i
  simpa [basis, dotProduct_single] using he (basis i)

lemma pull_exact (φ : Smooth) (T : SkyRot) : pull T (exactForm φ) = exactForm (rotateTest φ T) := by
  apply Lp.ext
  filter_upwards [pull_ae T (exactForm φ),T.hmp.quasiMeasurePreserving.ae (exactForm_apply φ),
    exactForm_apply (rotateTest φ T)] with x hx hy hz
  rw [hx,hy,hz,liftOp_apply,ofLpL_lift,pt_map,rotate_slope]

/-- Closed Hilbert space of exact forms. -/
def exactSpace : Submodule ℝ Vec :=
  (Submodule.span ℝ (range exactForm)).topologicalClosure

instance : CompleteSpace exactSpace :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

lemma exact_mem (φ : Smooth) : exactForm φ ∈ exactSpace :=
  subset_closure (Submodule.subset_span ⟨φ,rfl⟩)


lemma exact_le {Z : Submodule ℝ Vec} (hz : IsClosed (Z : Set Vec))
    (h : ∀ φ : Smooth, exactForm φ ∈ Z) : exactSpace ≤ Z := by
  have hs : Submodule.span ℝ (range exactForm) ≤ Z :=
    Submodule.span_le.mpr (by rintro _ ⟨φ,rfl⟩; exact h φ)
  exact closure_minimal hs hz

theorem exact_stable : Stable exactSpace := by
  intro T
  have h : exactSpace ≤ exactSpace.comap (pull T).toLinearMap := by
    apply exact_le
    · exact (Submodule.isClosed_topologicalClosure _).preimage (pull T).continuous
    intro φ
    change pull T (exactForm φ) ∈ exactSpace
    rw [pull_exact]
    exact exact_mem _
  exact fun _ hv => h hv

theorem exact_ext {u : Vec} (hu : u ∈ exactSpace) {v : Vec}
    (h : ∀ φ : Smooth, ⟪v,exactForm φ⟫ = 0) : ⟪v,u⟫ = 0 := by
  have he : exactSpace ≤ (innerSL ℝ v).ker := exact_le
    (ContinuousLinearMap.isClosed_ker _) h
  exact he hu

end

end NullPenrose.Uniformization.Global
