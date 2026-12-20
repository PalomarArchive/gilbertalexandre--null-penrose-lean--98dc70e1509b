module

public import NullPenrose.Uniformization.FGAdSSource


/-!
# Affine-coordinate rigidity in components

Conversion of the intrinsic half-sheet result to the angular coefficients,
the incoming trace and the mixed Einstein component. The initial speed
enters the normal connection through its tangential logarithmic derivative.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace AffineChart


variable {S : Source} {q : Base → Endo} {c : V3 → ℝ}

/-- Full half-sheet rigidity in the original affine chart. -/
def Radial (M : Raw) (ν a : ℝ) (c : V3 → ℝ) : Prop :=
  ∀ x ∈ S2, 0 < c x ∧
    (∀ b, b ⬝ᵥ x = 0 → M.d (atH (0,x)) other ell (horizontal b)/2 =
      fderiv ℝ c x b / c x) ∧
    ∀ s ≥ 0, let y := atH (s,x)
      ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
        let i := horizontal u
        let j := horizontal v
        M.g y i j = (a+c x*s)^2*(u ⬝ᵥ v) ∧
        (M.g y i i = 1 → M.g y j j = 1 → M.g y i j = 0 →
          M.einstein ν y i j ell other = 0 ∧
          (s = 0 → M.K y i other i + M.K y j other j = 0))

lemma Metric.slope_tangent (hq : Metric S q) (hc : ContDiff ℝ 1 c) (he : Speed q c)
    (x : Sph) {b : V3} (hb : b ⬝ᵥ pt x = 0) :
    ((S.initialSpeed x)⁻¹ • tgrad (S.initialSpeed ∘ pole) (pt x)) ⬝ᵥ b =
      fderiv ℝ c (pt x) b / c (pt x) := by
  have hf : S.initialSpeed ∘ pole = c ∘ CK.radial :=
    funext fun _ => (hq.speed he _).symm
  have hs : DifferentiableAt ℝ CK.radial (pt x) :=
    (CK.radial_smooth (v := pt x) (Schauder.sph_ne_zero x)).differentiableAt one_ne_zero
  rw [smul_dotProduct,smul_eq_mul,tgrad_dot_tan hb,hf,
    fderiv_comp _ (hc.differentiable one_ne_zero _) hs, ContinuousLinearMap.comp_apply,
    radial_pt,fderiv_radial_pt,project_apply,dotProduct_comm _ b,hb,zero_smul,sub_zero,
    hq.speed he,div_eq_mul_inv,mul_comm]

lemma Metric.torsion_iff (hq : Metric S q) (hc : ContDiff ℝ 1 c) (he : Speed q c) (x : Sph) :
    tproj (pt x) (S.M.torsion (0,pt x)) =
      (S.initialSpeed x)⁻¹ • tgrad (S.initialSpeed ∘ pole) (pt x) ↔
      ∀ b, b ⬝ᵥ pt x = 0 → S.M.d (atH (0,pt x)) other ell (horizontal b)/2 =
        fderiv ℝ c (pt x) b / c (pt x) := by
  constructor
  · intro h b hb
    rw [← hq.slope_tangent hc he x hb,← h,tproj_dot_tan hb,S.M.torsion_dot]
  · intro h
    let B := tproj (pt x) (S.M.torsion (0,pt x))
    let C := (S.initialSpeed x)⁻¹ • tgrad (S.initialSpeed ∘ pole) (pt x)
    have hb : (B-C) ⬝ᵥ pt x = 0 := by
      dsimp only [B,C]
      rw [sub_dotProduct,tproj_tangent (pt_dot_self x),smul_dotProduct,
        tgrad_tan _ _ (pt_dot_self x),smul_zero,sub_zero]
    change B = C
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct,tproj_dot_tan hb,S.M.torsion_dot,hq.slope_tangent hc he x hb,h _ hb,sub_self]

theorem Metric.radial_iff {ν : ℝ} (h : Conditions S.M ν) (hq : Metric S q)
    (hc : ContDiff ℝ 1 c) (he : Speed q c) :
    (S.sheet ν).Schwarzschild (S.sheet ν).horizon ↔ Radial S.M ν (areaRadius q) c := by
  rw [hq.area.2]
  constructor
  · intro hs x hx
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    let y := skyPt (θ,φ)
    change 0 < c (pt y) ∧ _
    have hh := (S.schwarzschild_iff ν).mpr hs
    refine ⟨(hq.speed he y).symm ▸ hh.expanding y, (hq.torsion_iff hc he y).mp
      (hh.torsion y),?_⟩
    intro s hs'
    dsimp only
    intro u v hu hv
    refine ⟨?_,fun huu hvv huv => ?_⟩
    · have hv' := hh.metric y s hs' u v hu hv
      rw [← hq.speed he y] at hv'
      exact hv'
    · have ht := standard (S.split (s,pt y) hx hs') hu hv huu hvv huv
      refine ⟨hh.energy y s hs' _ _ ht,fun hz => ?_⟩
      subst s
      exact hh.pressure y _ _ ht
  · intro H
    have hp (x : Sph) := H (pt x) (pt_dot_self x)
    refine ⟨fun x => ?_,?_,?_,fun x => (hq.torsion_iff hc he x).mpr (hp x).2.1,?_⟩
    · change 0 < S.initialSpeed x
      exact (hq.speed he x) ▸ (hp x).1
    · intro x s hs u v hu hv
      change S.angular (s,pt x) u ⬝ᵥ v =
        (S.initialRadius+S.initialSpeed x*s)^2 * (u ⬝ᵥ v)
      rw [S.angular_pair,← hq.speed he,dotProduct_comm u v]
      exact ((hp x).2.2 s hs v u hv hu).1
    · intro x
      obtain ⟨u,v,hu,hv,huu,hvv,huv,_⟩ := (h 0 le_rfl _ (pt_dot_self x)).2.2.2
      have ht := standard (S.split (0,pt x) (pt_dot_self x) le_rfl) hu hv huu hvv huv
      change S.trace (x,0) = 0
      rw [← Source.point_eq (x := x) (s := 0) le_rfl] at ht
      rw [S.trace_eq ht,Source.point_eq (s := 0) le_rfl]
      exact (((hp x).2.2 0 le_rfl u v hu hv).2 huu hvv huv).2 rfl
    · intro x s hs
      obtain ⟨u,v,hu,hv,huu,hvv,huv,_⟩ := (h s hs _ (pt_dot_self x)).2.2.2
      have ht := standard (S.split (s,pt x) (pt_dot_self x) hs) hu hv huu hvv huv
      change S.density ν (x,s) = 0
      rw [← Source.point_eq (x := x) hs] at ht
      rw [S.density_eq ν ht,Source.point_eq hs,Tetrad.einstein_standard]
      exact (((hp x).2.2 s hs u v hu hv).2 huu hvv huv).1

end AffineChart
end GaussianEnd

end NullPenrose.Uniformization.FG
end
