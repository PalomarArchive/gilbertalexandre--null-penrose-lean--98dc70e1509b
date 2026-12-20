module

public import NullPenrose.Characteristic.GaugeAdmissible

/-!
# A characteristic hypersurface in the old generator parameter

The induced two-metric and the inaffinity are both taken directly from
the ambient metric. We require a positive final expansion in the old
parameter. Neither its value nor an optical evolution law is prescribed.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

/-- Null coordinates on the given hypersurface. The time coordinate
is an arbitrary increasing generator parameter. -/
structure Geometry where
  M : Raw
  T : V3 → ℝ
  smooth : ContDiff ℝ 6 M.g
  cut : ContDiff ℝ 6 T
  frame : M.HorizonFrame T
  spacelike : ∀ z ∈ tube T, ∀ v : V3, v ⬝ᵥ z.2 = 0 → v ≠ 0 →
    0 < M.g (atH z) (horizontal v) (horizontal v)
  expanding : ∀ x ∈ S2, ∀ u v : V3,
    (Tetrad.standard (horizontal u) (horizontal v)).Valid M (atH (T x,x)) →
      0 < M.d (atH (T x,x)) ell (horizontal u) (horizontal u) +
        M.d (atH (T x,x)) ell (horizontal v) (horizontal v)

/-- A smooth parametrization of the final cut by a round sky, up to a
pointwise conformal factor. Its regularity will follow from the metric. -/
structure Sky (G : Geometry) where
  φ : V3 → V3
  smooth : ContDiff ℝ 6 φ
  bij : BijOn φ S2 S2
  conformal : ∀ x ∈ S2, ∃ r : ℝ, 0 < r ∧
    ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
      G.M.g (atH (G.T (φ x),φ x))
        (horizontal (fderiv ℝ φ x u)) (horizontal (fderiv ℝ φ x v)) = r ^ 2 * (u ⬝ᵥ v)

namespace Sky

variable {G : Geometry} (S : Sky G)

def T := G.T ∘ S.φ
def angular := fderiv ℝ S.φ
def old (z : Base) : Base := (z.1, S.φ z.2)
def point (z : Base) := atH (S.old z)
def A (x v : V3) := horizontal (S.angular x v)
def κ (z : Base) := G.M.inaffinity (S.old z)

lemma sky : MapsTo S.φ S2 S2 := S.bij.mapsTo

lemma T_C6 : ContDiff ℝ 6 S.T := G.cut.comp S.smooth

lemma T_pos (x : V3) (hx : x ∈ S2) : 0 < S.T x := G.frame.pos _ (S.sky hx)

lemma angular_C5 : ContDiff ℝ 5 S.angular := S.smooth.fderiv_right (by norm_num)

lemma angular_tan {x v : V3} (hx : x ∈ S2) (hv : v ⬝ᵥ x = 0) :
    S.angular x v ⬝ᵥ S.φ x = 0 := map_tangent (S.smooth.of_le (by norm_num)) S.sky hx hv

lemma point_C6 : ContDiff ℝ 6 S.point :=
  atH_smooth.comp (contDiff_fst.prodMk (S.smooth.comp contDiff_snd))

lemma A_C5 (v : V3) : ContDiff ℝ 5 (fun x => S.A x v) :=
  contDiff_const.prodMk (contDiff_const.prodMk (S.angular_C5.clm_apply contDiff_const))

lemma κ_C5 : ContDiff ℝ 5 S.κ :=
  (((((G.smooth.fderiv_right (by norm_num)).comp (S.point_C6.of_le (by norm_num))).clm_apply
    contDiff_const).clm_apply contDiff_const).clm_apply contDiff_const).div_const _

lemma A_add (x v w : V3) : S.A x (v + w) = S.A x v + S.A x w := by
  rw [A,map_add,horizontal_add]
  rfl

lemma A_smul (x v : V3) (c : ℝ) : S.A x (c • v) = c • S.A x v := by
  rw [A,map_smul,horizontal_smul]
  rfl

lemma A_ne {x v : V3} (hx : x ∈ S2) (hv : v ⬝ᵥ x = 0) (hne : v ≠ 0) :
    S.angular x v ≠ 0 := by
  intro h
  obtain ⟨r,hr,he⟩ := S.conformal _ hx
  have hh := he v v hv hv
  change fderiv ℝ S.φ x v = 0 at h
  rw [h,show horizontal 0 = 0 from rfl,map_zero] at hh
  exact (mul_ne_zero (pow_ne_zero 2 hr.ne') (dotProduct_self_eq_zero.not.mpr hne)) hh.symm

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
