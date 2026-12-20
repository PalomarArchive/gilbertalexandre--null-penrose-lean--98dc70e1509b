module

public import NullPenrose.Uniformization.SkyTensors

/-!
# The geometric exponential pullback on the actual sky

The coefficient algebra has one component for every pair of projected
ambient basis vectors. The directional derivatives in `jets` are read
from the compatible first jet of the field. Consequently the Banach
algebra formula evaluates to the genuine angular pullback on all tangent
vectors. The nonlinear image and its first variation both lie in the
closed subspace of symmetric tangential tensors.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK
open SphericalExp GeometricPullback

/-- The scalar conformal exponent and the normalized angular displacement. -/
abbrev E := Scalar × Sky.W

def field (e : E) := extension e.2.val.1
def changeSky (e : E) := move (field e)

lemma field_regular (e : E) : Field (field e) := IsJet.toField e.2.property
lemma field_gauge (e : E) : Gauge (field e ∘ pt) := IsJet.toGauge e.2.property
lemma field_der (e : E) (x : Sph) :
    fderiv ℝ (field e) (pt x) = mat e.2.val.2 x := IsJet.fderiv_pt e.2.property x

lemma changeSky_unit (e : E) (x : Sph) :
    changeSky e (pt x) ⬝ᵥ changeSky e (pt x) = 1 :=
  move_unit (pt_dot_self x) ((field_regular e).tan x)

def rawL : E →L[ℝ] Raw := Sky.W.subtypeL.comp (ContinuousLinearMap.snd ℝ Scalar Sky.W)

def valL : E →L[ℝ] V := (ContinuousLinearMap.fst ℝ V M).comp rawL

def derL : E →L[ℝ] M := (ContinuousLinearMap.snd ℝ V M).comp rawL

def jets : Jets E M where
  x := fun i _ => Scalar.ofRegular _ (holder_coord i)
  u := fun i j => round (j.1,i)
  v := fun i j => round (j.2,i)
  Λ := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ Scalar Sky.W
  X := ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun _ =>
    (ContinuousLinearMap.proj i).comp valL
  U := ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (j.1,i)).comp derL
  V := ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (j.2,i)).comp derL

/-- Evaluate one component of a coefficient at a point. -/
def sample (x : Sph) (ij : Index) : M →A[ℝ] ℝ where
  toFun A := A ij x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  cont := (Scalar.atSky x).continuous.comp (continuous_apply ij)

lemma sample_x (x : Sph) (ij : Index) : evalV (sample x ij) jets.x = pt x := rfl

lemma sample_u (x : Sph) (ij : Index) :
    evalV (sample x ij) jets.u = project (pt x) (basis ij.1) := by
  ext k
  rw [← mat_round, mat_basis]
  rfl

lemma sample_v (x : Sph) (ij : Index) :
    evalV (sample x ij) jets.v = project (pt x) (basis ij.2) := by
  ext k
  rw [← mat_round, mat_basis]
  rfl

lemma field_project (e : E) (x : Sph) (u : V3) :
    fderiv ℝ (field e) (pt x) (project (pt x) u) = mat e.2.val.2 x u := by
  have h : IsJet e.2.val := e.2.property
  rw [field_der, project_apply, map_sub, map_smul, h.normal, smul_zero, sub_zero]

theorem sample_jet (e : E) (x : Sph) (ij : Index) :
    GeometricPullback.Represents jets (sample x ij) e (field e) := by
  refine ⟨((field_regular e).c1 x).differentiableAt one_ne_zero, ?_, ?_, ?_⟩
  · rw [sample_x, field, extension_pt]
    rfl
  · rw [sample_x, sample_u, field_project]
    ext i
    rw [mat_basis]
    rfl
  · rw [sample_x, sample_v, field_project]
    ext i
    rw [mat_basis]
    rfl

lemma pull_component (e : E) (x : Sph) (i j : Fin 3) :
    pull jets e (i,j) x = Real.exp (2 * e.1 x) *
      (angular (changeSky e) x (basis i) ⬝ᵥ angular (changeSky e) x (basis j)) := by
  have h := eval_pull jets (sample x (i,j)) (sample_jet e x (i,j))
  rw [sample_x, sample_u, sample_v] at h
  exact h

lemma variation_component (e : E) (x : Sph) (i j : Fin 3) :
    variation jets e (i,j) x =
      2 * e.1 x * (project (pt x) (basis i) ⬝ᵥ project (pt x) (basis j)) +
      deform (field e) (pt x) (project (pt x) (basis i)) (project (pt x) (basis j)) := by
  have h := eval_variation jets (sample x (i,j)) (sample_jet e x (i,j))
  rw [sample_x, sample_u, sample_v] at h
  exact h

lemma bilinear_component (A : M) (x : Sph) (i j : Fin 3) :
    pair (mat A x) (ContinuousLinearMap.id ℝ V3) (basis i) (basis j) = A (i,j) x := by
  rw [pair_apply, ContinuousLinearMap.id_apply, ← mat_basis A x i j, single_dot j (mat A x (basis i))]
  rfl

/-- All projected components agree with the angular metric. -/
theorem pull_all (e : E) (x : Sph) (u v : V3) :
    mat (pull jets e) x u ⬝ᵥ v = Real.exp (2 * e.1 x) *
      (angular (changeSky e) x u ⬝ᵥ angular (changeSky e) x v) := by
  have he : pair (mat (pull jets e) x) (ContinuousLinearMap.id ℝ V3) =
      Real.exp (2 * e.1 x) • pair (angular (changeSky e) x) (angular (changeSky e) x) := by
    apply form_ext
    intro i j
    rw [bilinear_component, pull_component]
    rfl
  exact DFunLike.congr_fun (DFunLike.congr_fun he u) v

theorem pull_tangent (e : E) {x : Sph} {u v : V3}
    (hu : pt x ⬝ᵥ u = 0) (hv : pt x ⬝ᵥ v = 0) :
    mat (pull jets e) x u ⬝ᵥ v = Real.exp (2 * e.1 x) *
      (fderiv ℝ (changeSky e) (pt x) u ⬝ᵥ fderiv ℝ (changeSky e) (pt x) v) := by
  rw [pull_all, angular_tan _ hu, angular_tan _ hv]

/-- First variation on the entire ambient space after projecting the
arguments onto the tangent plane. -/
theorem variation_all (e : E) (x : Sph) (u v : V3) :
    mat (variation jets e) x u ⬝ᵥ v =
      2 * e.1 x * (project (pt x) u ⬝ᵥ project (pt x) v) +
      deform (field e) (pt x) (project (pt x) u) (project (pt x) v) := by
  let P := project (pt x)
  let D := angular (field e) x
  have he : pair (mat (variation jets e) x) (ContinuousLinearMap.id ℝ V3) =
      (2 * e.1 x) • pair P P + (pair D P + pair P D) := by
    apply form_ext
    intro i j
    rw [bilinear_component, variation_component]
    rfl
  exact DFunLike.congr_fun (DFunLike.congr_fun he u) v

theorem variation_tangent (e : E) {x : Sph} {u v : V3}
    (hu : pt x ⬝ᵥ u = 0) (hv : pt x ⬝ᵥ v = 0) :
    mat (variation jets e) x u ⬝ᵥ v =
      2 * e.1 x * (u ⬝ᵥ v) + deform (field e) (pt x) u v := by
  rw [variation_all, project_eq hu, project_eq hv]

theorem pull_covariant (e : E) : Covariant (pull jets e) := by
  refine ⟨fun x => ?_, fun x u v => ?_⟩
  · ext i
    rw [single_dot i (mat (pull jets e) x (pt x)), pull_all, angular, ContinuousLinearMap.comp_apply, project_self,
      map_zero, zero_dotProduct, mul_zero]
    rfl
  · rw [pull_all, pull_all, dotProduct_comm (angular _ _ u)]

theorem variation_covariant (e : E) : Covariant (variation jets e) := by
  refine ⟨fun x => ?_, fun x u v => ?_⟩
  · ext i
    rw [single_dot i (mat (variation jets e) x (pt x)), variation_all, project_self]
    simp [deform]
  · rw [variation_all, variation_all, deform, deform,
      dotProduct_comm (project (pt x) u) (project (pt x) v),
      dotProduct_comm (project (pt x) u), dotProduct_comm (project (pt x) v) (fderiv _ _ _ _)]
    ring

theorem round_eq : jets.u ⬝ᵥ jets.v = round := by
  rw [← pull_zero]
  exact Covariant.ext (pull_covariant _) round_covariant fun x u v hu hv => by
    rw [pull_tangent _ hu hv, mat_round, project_eq hu]
    have he : changeSky 0 = id := by
      funext p
      simp [changeSky, move, field, extension, expS_zero]
    simp [he]

end

end NullPenrose.Uniformization.Sky
