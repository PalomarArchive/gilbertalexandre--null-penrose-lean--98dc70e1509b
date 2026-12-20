module

public import NullPenrose.ShearedComplete.MetricIncoming

/-!
# Angular derivatives in round normal frames

At one point the projected ambient derivative equals the round covariant
derivative for tensors preserving the tangent-normal splitting. The
equality is local on the part of the sky below the moving cut.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)

namespace Angular

def restrict (M : Base → Endo) (z : Base) : Endo := tangentPart z.2 (M z)

lemma smooth {M : Base → Endo} {k : WithTop ℕ∞} (h : ContDiff ℝ k M) :
    ContDiff ℝ k (restrict M) := smooth_tangentPart contDiff_snd h

lemma block_eq (M : Base → Endo) (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock (restrict M) ω s = skyBlock M ω s := block_tangentPart (axes_frame ω) _

lemma tangent_ext {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x) {M N : Endo}
    (h : block U M = block U N) : tangentPart x M = tangentPart x N := by
  apply ContinuousLinearMap.ext
  intro v
  have he : project U (tangentPart x M v) = project U (tangentPart x N v) := by
    rw [block_projected F,block_projected F,h]
  have h0 : tangentPart x M v ⬝ᵥ U 0 = tangentPart x N v ⬝ᵥ U 0 := congrFun he 0
  have h1 : tangentPart x M v ⬝ᵥ U 1 = tangentPart x N v ⬝ᵥ U 1 := congrFun he 1
  have ht (A : Endo) : tangentPart x A v ⬝ᵥ x = 0 := by
    rw [tangentPart_apply, tproj_tangent F.hxx]
  rw [F.decomp (tangentPart x M v),h0,h1,ht,← ht N,← F.decomp]

lemma congr_cap {M N : Base → Endo} (hm : ContDiff ℝ 1 M) (hn : ContDiff ℝ 1 N)
    {T : V3 → ℝ} (ht : Continuous T) {s : ℝ}
    (he : ∀ ω, s < T (nVec ω.1 ω.2) → skyBlock M ω s = skyBlock N ω s)
    {ω : ℝ × ℝ} (hs : s < T (nVec ω.1 ω.2)) :
    angularJet M ω s = angularJet N ω s := by
  have hp (θ φ : ℝ) (h : s < T (nVec θ φ)) :
      restrict M (s,nVec θ φ) = restrict N (s,nVec θ φ) :=
    tangent_ext (axes_frame (θ,φ)) (he _ h)
  funext i
  have hi : axes ω i ⬝ᵥ axes ω i = 1 := (Tensor.unit (axes_frame ω) i i).trans
    (Matrix.one_apply_eq i)
  have hn' : nVec ω.1 ω.2 ⬝ᵥ axes ω i = 0 :=
    (dotProduct_comm _ _).trans (Screen.tangent (axes_frame ω) i)
  exact congrArg (block (axes ω)) (fderiv_cap (contDiff_slice (smooth hm) s)
    (contDiff_slice (smooth hn) s) ht hp hs hi hn')

def probe (x v : V3) (t : ℝ) := x + t • v

lemma probe_zero (x v : V3) : probe x v 0 = x := by simp [probe]

lemma probe_deriv (x v : V3) : HasDerivAt (probe x v) v 0 := by
  exact (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)

lemma derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : V3 → F} (hm : ContDiff ℝ 1 M) (x v : V3) :
    HasDerivAt (fun t => M (probe x v t)) (fderiv ℝ M x v) 0 :=
  (hm.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (probe_deriv x v) (probe_zero x v).symm

lemma dot_projection (x u v : V3) :
    tproj x u ⬝ᵥ v = u ⬝ᵥ tproj x v := by
  rw [tproj,tproj,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,dotProduct_comm x v,mul_comm]

lemma projection_deriv {x u : V3} (h : u ⬝ᵥ x = 0) (v : V3) :
    HasDerivAt (fun t => tproj (probe x v t) u) (-(u ⬝ᵥ v) • x) 0 := by
  have ht := probe_deriv x v
  have hc := hasDerivAt_const (0:ℝ) u
  refine (hc.sub ((hasDerivAt_dot hc ht).smul ht)).congr_deriv ?_
  rw [probe_zero,h,zero_smul,zero_dotProduct,zero_add,zero_add,zero_sub]
  module

lemma deriv_block {M : ℝ → Endo} {D : Endo} {s : ℝ} (h : HasDerivAt M D s)
    (U : Fin 2 → V3) : HasMatrixDerivAt (fun t => block U (M t)) (block U D) s := by
  intro i j
  exact (hasDerivAt_dot (h.clm_apply (hasDerivAt_const s (U j)))
    (hasDerivAt_const s (U i))).congr_deriv (by simp [block])

/-- The field preserves the normal line and the tangent plane at x. -/
structure Split (x : V3) (M : Endo) : Prop where
  normal : ∀ v, v ⬝ᵥ x = 0 → M x ⬝ᵥ v = 0
  tangent : ∀ v, v ⬝ᵥ x = 0 → M v ⬝ᵥ x = 0

lemma split_restrict {x : V3} (hx : x ∈ S2) (M : Endo) : Split x (tangentPart x M) where
  normal v _ := by
    have h0 : tproj x x = 0 := by
      rw [tproj, show x ⬝ᵥ x = 1 from hx, one_smul,sub_self]
    rw [tangentPart_apply, h0,map_zero]
    simp [tproj]
  tangent _ _ := by rw [tangentPart_apply,tproj_tangent hx]

lemma projection_jet {M : V3 → Endo} (hm : ContDiff ℝ 1 M) {x : V3}
    {U : Fin 2 → V3} (F : Frame (U 0) (U 1) x) (h : Split x (M x)) (v : V3) :
    block U (fderiv ℝ (fun y => tangentPart y (M y)) x v) = block U (fderiv ℝ M x v) := by
  have hh := derivative (smooth_tangentPart contDiff_id hm) x v
  ext i j
  apply (deriv_block hh U i j).unique
  have hu := projection_deriv (Screen.tangent F j) v
  have hw := projection_deriv (Screen.tangent F i) v
  have hd := hasDerivAt_dot ((derivative hm x v).clm_apply hu) hw
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall (fun t => ?_))).congr_deriv ?_
  · exact (congrArg (fun w => w ⬝ᵥ U i) (tangentPart_apply _ _ _)).trans (dot_projection _ _ _)
  · have hp (k : Fin 2) : tproj x (U k) = U k := by simp [tproj, Screen.tangent F k]
    rw [probe_zero, hp,hp, map_smul,add_dotProduct,smul_dotProduct,dotProduct_smul,
      h.normal _ (Screen.tangent F i), h.tangent _ (Screen.tangent F j)]
    simp [block]

lemma jet_raw {M : Base → Endo} (hm : ContDiff ℝ 1 M) (ω : ℝ × ℝ) (s : ℝ)
    (h : Split (nVec ω.1 ω.2) (M (s,nVec ω.1 ω.2))) (i : Fin 2) :
    angularJet M ω s i =
      block (axes ω) (fderiv ℝ (fun y => M (s,y)) (nVec ω.1 ω.2) (axes ω i)) :=
  projection_jet (contDiff_slice hm s) (axes_frame ω) h _

end Angular


end

end NullPenrose.ShearedFit
