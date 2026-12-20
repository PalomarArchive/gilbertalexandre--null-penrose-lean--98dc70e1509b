module

public import NullPenrose.Uniformization.FGAffineRigidity
public import NullPenrose.Uniformization.FGGaugeMatching

/-!
# Common affine geometry of intrinsic screen metrics

The raw metric, normal connection and matter of a finite strip determine
the restriction laws without any input coframe or fitted charge. Compute
the mixed component using the inverse two-metric and the Codazzi current,
and extend the resulting stress law to both endpoints by continuity.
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

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


open AngularFlow


open NullPenrose.ShearedFit.Tensor Optics
open NullPenrose.Characteristic.Momentum.Screen (Base)

namespace Screen

lemma inverse_pair {M : M2} (hm : M.det ≠ 0) (u v : Plane) :
    (inverse (Mᵀ * M) *ᵥ u) ⬝ᵥ v = Tilt.gram M u v := by
  have hi : inverse (Mᵀ * M) = inverse M * (inverse M)ᵀ := by
    rw [← Parallel.gram_inverse hm,← Matrix.mul_assoc,inverse_left _ hm,Matrix.one_mul]
  rw [hi,← Matrix.mulVec_mulVec,dotProduct_comm,Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose,dotProduct_comm,inverse,Matrix.transpose_smul,adj_transpose,
    Matrix.smul_mulVec,Matrix.smul_mulVec,← P_eq,← P_eq,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,Tilt.gram]
  ring

/-- Mixed stress component on the common affine sections, expressed using
only derivatives of the intrinsic metric and the normal connection of a
finite strip. -/
def mixed (S : ScreenMetric) (W : Base → V3) (e : Base → ℝ)
    (b : V3 → V3) (w : ℝ × ℝ) (s : ℝ) : ℝ :=
  let g := inverse (skyBlock S.q w s)
  let x := nVec w.1 w.2
  let l := Momentum.project (axes w) (b x)
  e (s,x) - s * ((g *ᵥ S.Jm W w s) ⬝ᵥ l) + s^2 * S.j w s * ((g *ᵥ l) ⬝ᵥ l)

variable {P : Sheet} {S : ScreenMetric} {W : Base → V3} {e p : Base → ℝ}
  {p₀ : V3 → ℝ} {F : Diffeo}

/-- Matching against a common physical sheet in any affine parameter,
prior to fitting, angular transport or a change of observer. -/
structure Identification (P : Sheet) (S : ScreenMetric) (W : Base → V3) (e : Base → ℝ)
    (p₀ : V3 → ℝ) (F : Diffeo) where
  scale : V3 → ℝ
  smooth : ContDiff ℝ 1 scale
  positive : ∀ x : Sph, 0 < scale (pt x)
  metric : ∀ (x : Sph), ∀ s ∈ Icc 0 (S.T (pt x)), ∀ u v : V3,
    u ⬝ᵥ pt x = 0 → v ⬝ᵥ pt x = 0 →
    S.q (s,pt x) u ⬝ᵥ v = P.q (F.φ x) (s / scale (pt x))
      (fderiv ℝ F.F (pt x) u) ⬝ᵥ fderiv ℝ F.F (pt x) v
  pressure : ∀ x, p₀ (pt x) = scale (pt x) * P.p (F.φ x)
  torsion : ∀ x b, b ⬝ᵥ pt x = 0 → W (0,pt x) ⬝ᵥ b =
    P.w (F.φ x) ⬝ᵥ fderiv ℝ F.F (pt x) b + backShift scale (pt x) ⬝ᵥ b
  matter : ∀ w, ∀ s ∈ Ioo 0 (S.T (nVec w.1 w.2)), mixed S W e (backShift scale) w s =
    P.e (F.φ (skyPt w)) (s / scale (pt (skyPt w)))

variable (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
  (hd : S.Dominant W e) (h₀ : ∀ x ∈ S2, 0 ≤ p (0,x))

lemma induced_mixed (b : V3 → V3) (w : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Ioo 0 (S.T (nVec w.1 w.2))) :
    (S.induced W e p hW he hp hd h₀).shiftE b (s,nVec w.1 w.2) = mixed S W e b w s := by
  let S' := S.induced W e p hW he hp hd h₀
  have hi := Ioo_subset_Icc_self hs
  have hm : (E (S'.X w) s)ᵀ * E (S'.X w) s = skyBlock S.q w s :=
    (S.realizes (S.convergence hd) w hi).1
  have hj : (S'.X w).j s = S.j w s := (S.realizes (S.convergence hd) w hi).2.1
  have hJ : components S'.Jm w s = S.Jm W w s := S.induced_current W e p hW he hp hd h₀ w hi
  have hM := (det_E_pos (S'.X w) hs.1.le).ne'
  change S'.shiftE b _ = _
  rw [S'.shiftE_eq w b hi,S'.J_eq w hs,hJ,Tilt.energy,hj]
  dsimp only [mixed]
  rw [← hm,inverse_pair hM,inverse_pair hM]
  rfl

namespace Identification

variable (M : Identification P S W e p₀ F)

lemma induced_matter (x : Sph) (s : ℝ) (hs : s ∈ Icc 0 (S.T (pt x))) :
    (S.induced W e p hW he hp hd h₀).shiftE (backShift M.scale) (s,pt x) =
      P.e (F.φ x) (s / M.scale (pt x)) := by
  obtain ⟨w,hw⟩ := represents x
  have hx : skyPt w = x := sph_ext hw
  subst x
  let S' := S.induced W e p hW he hp hd h₀
  have h₁ := (S'.shiftE_cont (continuous_const (y := backShift M.scale (pt (skyPt w))))).comp
    (continuous_id.prodMk (continuous_const (y := pt (skyPt w))))
  have h₂ := (P.e_cont.uncurry_left (F.φ (skyPt w))).comp
    (continuous_id.div_const (M.scale (pt (skyPt w))))
  rw [← closure_Ioo (S.hT _ (pt_dot_self _)).ne] at hs
  refine closure_minimal (s := Ioo 0 (S.T (pt (skyPt w)))) ?_ (isClosed_eq h₁ h₂) hs
  intro t ht
  exact (induced_mixed hW he hp hd h₀ (backShift M.scale) w ht).trans (M.matter w t ht)

def induced (hi : ∀ x, p (0,x) = p₀ x) :
    P.Restriction (S.induced W e p hW he hp hd h₀) F where
  scale := M.scale
  smooth := M.smooth
  positive := M.positive
  metric w s hs := by
    refine (S.realizes (S.convergence hd) w hs).1.trans ?_
    ext i j
    exact M.metric (skyPt w) s hs _ _ (Screen.tangent (axes_frame w) j)
      (Screen.tangent (axes_frame w) i)
  pressure x := (hi _).trans (M.pressure x)
  torsion x v hv := by
    rw [connection,tproj_dot_tan hv]
    exact M.torsion x v hv
  matter x s hs := M.induced_matter hW he hp hd h₀ x s hs

end Identification
def Identification.relabel (M : Identification P S W e p₀ F) {F' : Diffeo}
    (heq : ∀ x, F.φ x = F'.φ x) : Identification P S W e p₀ F' where
  scale := M.scale
  smooth := M.smooth
  positive := M.positive
  metric x s hs u v hu hv := by
    have hd (y : Sph) : F.F (pt y) = F'.F (pt y) := by rw [F.f_eq,F'.f_eq,heq]
    rw [← heq,M.metric x s hs u v hu hv,
      derivative_on_sphere (F.diff x) (F'.diff x) hd ((dotProduct_comm _ _).trans hu),
      derivative_on_sphere (F.diff x) (F'.diff x) hd ((dotProduct_comm _ _).trans hv)]
  pressure x := by rw [← heq]; exact M.pressure x
  torsion x v hv := by
    have hd (y : Sph) : F.F (pt y) = F'.F (pt y) := by rw [F.f_eq,F'.f_eq,heq]
    rw [← heq,M.torsion x v hv,
      derivative_on_sphere (F.diff x) (F'.diff x) hd ((dotProduct_comm _ _).trans hv)]
  matter w s hs := by rw [← heq]; exact M.matter w s hs

end Screen
end Rest

end NullPenrose.Uniformization.FG
end
