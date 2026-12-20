module

public import NullPenrose.Uniformization.BondiLocalSection

/-!
# Curvature regularity on a family of affine levels

In a neighbourhood of each point the screen has positive determinant
and trace. The Cartan density is a second-order angular operator in
the screen metric. It therefore extends continuously across the
initial cut.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

open Momentum Momentum.Screen Tensor NullPenrose.ShearedFit.Horizon.Gaussian

namespace SectionAt

variable {k : WithTop ℕ∞} {z : Base3} {Q : ℝ → V3 → End3}

lemma tangent_part (h : SectionAt k Q z) :
    SectionAt k (fun s y => tangentPart y (Q s y)) z :=
  (point.prod h).comp (g := fun p => tangentPart p.1 p.2)
    (smooth_tangentPart contDiff_fst contDiff_snd)

lemma adjoint (h : SectionAt k Q z) :
    SectionAt k (fun s y => adjugate y (Q s y)) z :=
  (point.prod h).comp (g := fun p => adjugate p.1 p.2)
    (smooth_adjugate contDiff_fst contDiff_snd)

lemma screen_trace (h : SectionAt k Q z) :
    SectionAt k (fun s y => Screen.tr y (Q s y)) z :=
  (point.prod h).comp (g := fun p => Screen.tr p.1 p.2)
    (Screen.tr_smooth contDiff_fst contDiff_snd)

lemma determinant (h : SectionAt k Q z) :
    SectionAt k (fun s y => Screen.det y (tangentPart y (Q s y))) z :=
  (point.prod h.tangent_part).comp (g := fun p => Screen.det p.1 p.2)
    (Screen.det_smooth contDiff_fst contDiff_snd)

def cols (p : V3 × (V3 →L[ℝ] End3)) : V3 :=
  fun i => Screen.tr p.1 (p.2.flip (Pi.single i 1))

lemma cols_smooth : ContDiff ℝ k cols := by
  apply contDiff_pi.mpr
  intro i
  exact Screen.tr_smooth contDiff_fst (contDiff_clm_apply_iff.mpr fun _ =>
    (contDiff_snd.clm_apply contDiff_const).clm_apply contDiff_const)

lemma tangent {U : ℝ → V3 → V3} (h : SectionAt k U z) :
    SectionAt k (fun s y => tproj y (U s y)) z :=
  (point.prod h).comp (g := fun p => tproj p.1 p.2)
    (contDiff_tproj contDiff_fst contDiff_snd)

variable {s : ℝ} {x : Sph} (hs : 0 ≤ s) (hp : Surface.Positive (Q s))
include hs hp

lemma density (h : SectionAt k Q (s,pt x)) :
    SectionAt k (fun t => Surface.density (Q t)) (s,pt x) :=
  h.determinant.sqrt hs (hp.det (pt_dot_self x)).ne'

lemma cofactor (h : SectionAt k Q (s,pt x)) :
    SectionAt k (fun t => Surface.cofactor (Q t)) (s,pt x) := by
  have hd := density hs hp h
  have ht : 0 < Screen.tr (pt x) (Q s (pt x)) + 2 * Surface.density (Q s) (pt x) :=
    add_pos (hp.trace (pt_dot_self x)) (mul_pos (by norm_num) (Gauss.area_pos hp x))
  have hk := (h.screen_trace.add ((const 2).mul hd)).sqrt hs ht.ne'
  exact (((const 1).div hk hs (sqrt_pos.mpr ht).ne').smul
    (h.add (hd.smul (const (ContinuousLinearMap.id ℝ V3)))).tangent_part).adjoint

lemma flux (h : SectionAt 2 Q (s,pt x)) :
    SectionAt 1 (fun t => Surface.flux (Q t)) (s,pt x) := by
  have hd := density hs hp (h.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num))
  have hc := cofactor hs hp h
  have h₁ := hc.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have h₂ := hc.spatial_deriv (show (1:WithTop ℕ∞)+1 ≤ 2 by norm_num)
  have h₃ := (point.prod h₂).comp cols_smooth
  exact ((const 1).div hd hs (Gauss.area_pos hp x).ne').smul
    (h₁.clm h₃.tangent).tangent

lemma gauss (h : SectionAt 2 Q (s,pt x)) :
    SectionAt 0 (fun t y => (1 - Rest.divergence (Surface.flux (Q t)) y) /
      Surface.density (Q t) y) (s,pt x) :=
  ((const 1).sub (flux hs hp h).divergence).div
    ((density hs hp h).of_le (by norm_num)) hs (Gauss.area_pos hp x).ne'

end SectionAt

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
