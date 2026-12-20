module

public import NullPenrose.Uniformization.GlobalHilbert

/-!
# Changing angular labels in the variational equation

Orthogonality and the normalized spherical measure identify the
rotated weak solution, including its exact-gradient restriction.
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



lemma inverse_map (T : SkyRot) (x : Sph) :
    sphMap T.Rinv (inv_dot T) (T.map x) = x := sph_ext (inv_left T _)

def reverse (T : SkyRot) : SkyRot where
  R := T.Rinv
  Rinv := T.R
  hdot := inv_dot T
  hinv := inv_left T
  hmp := by
    have hm := (continuous_sphMap T.Rinv (inv_dot T)).measurable
    refine ⟨hm,?_⟩
    calc
      _ = Measure.map (sphMap T.Rinv (inv_dot T))
            (Measure.map T.map skyMeasure) := by rw [T.hmp.map_eq]
      _ = _ := by
        rw [Measure.map_map hm T.hmp.measurable,
          show (sphMap T.Rinv (inv_dot T)) ∘ T.map = id from funext (inverse_map T),
          Measure.map_id]

lemma adjoint (T : SkyRot) (v u : V3) : T.Rinv v ⬝ᵥ u = v ⬝ᵥ T.R u := by
  rw [← T.hdot (T.Rinv v) u,T.hinv]

def pull (T : SkyRot) : Vec →L[ℝ] Vec :=
  ((liftOp T.Rinv).compLpL 2 skyMeasure).comp
    (Lp.compMeasurePreservingₗᵢ ℝ T.map T.hmp).toContinuousLinearMap

lemma pull_ae (T : SkyRot) (v : Vec) :
    ∀ᵐ x ∂skyMeasure, pull T v x = liftOp T.Rinv (v (T.map x)) := by
  filter_upwards [(liftOp T.Rinv).coeFn_compLp (Lp.compMeasurePreserving T.map T.hmp v),
    Lp.coeFn_compMeasurePreserving v T.hmp] with x hx hy
  exact hx.trans (congrArg (liftOp T.Rinv) hy)

lemma pull_inner (T : SkyRot) (u v : Vec) : ⟪pull T u,pull T v⟫ = ⟪u,v⟫ := by
  rw [L2.inner_def,L2.inner_def,← T.integral_comp (fun x => ⟪u x,v x⟫)]
  refine integral_congr_ae ?_
  filter_upwards [pull_ae T u,pull_ae T v] with x hx hy
  simp only [hx,hy, ← dotE_eq_inner]
  exact inv_dot T _ _

lemma pull_reverse (T : SkyRot) (u : Vec) : pull T (pull (reverse T) u) = u := by
  apply Lp.ext
  filter_upwards [pull_ae T (pull (reverse T) u),
    T.hmp.quasiMeasurePreserving.ae (pull_ae (reverse T) u)] with x hx hy
  have he : (reverse T).map (T.map x) = x := inverse_map T x
  rw [hx,hy,he,liftOp_apply,liftOp_apply,ofLpL_lift,show (reverse T).Rinv = T.R from rfl,
    inv_left]
  rfl


/-- The rotated matrix coefficient. -/
def pullTensor (T : SkyRot) (A : Tensor) : Tensor :=
  ⟨fun x => T.Rinv.comp ((A (T.map x)).comp T.R),
    continuous_const.clm_comp
      ((A.continuous.comp T.continuous_map).clm_comp continuous_const)⟩

lemma Positive.pullTensor {A : Tensor} (h : Positive A) (T : SkyRot) :
    Positive (pullTensor T A) := by
  intro x v hv
  change 0 < T.Rinv (A (T.map x) (T.R v)) ⬝ᵥ v
  rw [adjoint]
  apply h
  intro hz
  exact hv (by rw [← inv_left T v, hz, map_zero])

lemma mult_pull (T : SkyRot) (A : Tensor) (u : Vec) :
    mult (pullTensor T A) (pull T u) = pull T (mult A u) := by
  apply Lp.ext
  filter_upwards [mult_apply (pullTensor T A) (pull T u), pull_ae T u,
    pull_ae T (mult A u), T.hmp.quasiMeasurePreserving.ae (mult_apply A u)]
    with x ha hu hb hv
  rw [ha,hu,hb,hv]
  change CK.lift (T.Rinv (A (T.map x) (T.R (T.Rinv (ofLpL (u (T.map x))))))) = _
  rw [T.hinv]
  rfl

/-- Invariance of the constrained Hilbert subspace. -/
def Stable (Z : Submodule ℝ Vec) : Prop := ∀ T : SkyRot, ∀ u ∈ Z, pull T u ∈ Z

theorem Stable.rotate {Z : Submodule ℝ Vec} [CompleteSpace Z] (hZ : Stable Z)
    {A : Tensor} (hA : Positive A) (b : Vec) (T : SkyRot) :
    (solution Z (pullTensor T A) (pull T b) : Vec) = pull T (solution Z A b) := by
  let w := solution Z A b
  let u : Z := ⟨pull T w,hZ T _ w.property⟩
  have he : solution Z (pullTensor T A) (pull T b) = u := by
    rw [solution_iff Z (hA.pullTensor T)]
    intro v
    let z : Z := ⟨pull (reverse T) v,hZ (reverse T) _ v.property⟩
    have hv : (v:Vec) = pull T z := (pull_reverse T v).symm
    change ⟪mult (pullTensor T A) (pull T w),(v:Vec)⟫ = _
    rw [mult_pull,hv,pull_inner,pull_inner]
    exact (solution_iff Z hA).mp (rfl : solution Z A b = w) z
  exact congrArg Subtype.val he

end

end NullPenrose.Uniformization.Global
