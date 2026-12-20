module

public import NullPenrose.Uniformization.FGWarpedMetric


/-!
# Connection of a spherical Gaussian block

The outgoing affine coefficient and the null cross term are constant
on the sheet. As a result, the Christoffel symbols with one outgoing
index involve only derivatives of the angular coefficient.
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

namespace GaussianEnd.Warped


open Collar (tan_ell tan_other)

lemma d_ell_const {F : Pair → ℝ} (h : ContDiff ℝ ∞ F) {c : ℝ}
    (hc : ∀ s, F (s,0) = c) (s : ℝ) : d F ell (s,0) = 0 := by
  let y : Event := (s,0,0)
  apply (d_line h y ell).unique
  apply (hasDerivAt_const (0:ℝ) c).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by simpa [base,affineLine,y,ell] using hc (s+t)

lemma d_horizontal (F : Pair → ℝ) (x : V3) (p : Pair) : d F (horizontal x) p = 0 := by
  rw [d,show base (horizontal x) = 0 from rfl,map_zero]

namespace Block

variable (P : Block) {z : Base} {u v : V3} {a b c e : Event}

lemma d_angular (w : V3) (ha : Tan z.2 a) (hb : Tan z.2 b) :
    P.raw.d (atH z) (horizontal w) a b = 0 := by
  rw [P.d_tangent _ ha hb]
  simp [d_horizontal]

lemma G_angular (w : V3) (b : Event) (hc : Tan z.2 c) (he : Tan z.2 e) :
    P.raw.G (atH z) (horizontal w) b c e =
      P.Q (z.1,0)*ddh (horizontal w) b c e := by
  rw [P.G_tangent _ _ hc he]
  simp [dd,d_horizontal]

lemma G_angular' (a : Event) (w : V3) (hc : Tan z.2 c) (he : Tan z.2 e) :
    P.raw.G (atH z) a (horizontal w) c e =
      P.Q (z.1,0)*ddh (horizontal w) a c e :=
  (P.raw.G_symm ..).trans (P.G_angular _ _ hc he)

lemma d_axis (a : Event) (hu : Tan z.2 (horizontal u)) (hb : Tan z.2 b) :
    P.raw.d (atH z) a (horizontal u) b =
      d P.Q a (z.1,0) * (u ⬝ᵥ b.2.2) := by
  rw [P.d_tangent _ hu hb]
  simp [Gaussian.inner,axial,crossTerm,horizontal]

lemma G_axis (a b : Event) (hu : Tan z.2 (horizontal u)) (he : Tan z.2 e) :
    P.raw.G (atH z) a b (horizontal u) e =
      dd P.Q a b (z.1,0) * (u ⬝ᵥ e.2.2) + P.Q (z.1,0)*ddh a b (horizontal u) e := by
  rw [P.G_tangent _ _ hu he]
  simp [Gaussian.inner,axial,crossTerm,horizontal]

lemma G_axis' (a b : Event) (hc : Tan z.2 c) (hu : Tan z.2 (horizontal u)) :
    P.raw.G (atH z) a b c (horizontal u) =
      dd P.Q a b (z.1,0) * (u ⬝ᵥ c.2.2) + P.Q (z.1,0)*ddh a b (horizontal u) c :=
  (P.raw.G_symm' ..).trans (P.G_axis _ _ hu hc)

lemma K_angular (hu : Tan z.2 (horizontal u)) (hv : Tan z.2 (horizontal v))
    (hc : Tan z.2 c) :
    P.raw.K (atH z) (horizontal u) (horizontal v) c =
      -(d P.Q c (z.1,0) * (u ⬝ᵥ v)) / 2 := by
  rw [Raw.K,P.d_angular _ hv hc,P.d_angular _ hu hc,P.d_axis _ hu hv]
  simp [horizontal]

lemma K_ell_angular (hu : Tan z.2 (horizontal u)) (hc : Tan z.2 c) :
    P.raw.K (atH z) ell (horizontal u) c =
      d P.Q ell (z.1,0) * (u ⬝ᵥ c.2.2) / 2 := by
  rw [Raw.K,P.d_angular _ (tan_ell _) hc,P.d_axis _ hu hc,
    Raw.d_symm _ _ c,P.d_axis _ hu (tan_ell _)]
  simp [ell]

lemma K_other_angular (hu : Tan z.2 (horizontal u)) (hc : Tan z.2 c) :
    P.raw.K (atH z) other (horizontal u) c =
      d P.Q other (z.1,0) * (u ⬝ᵥ c.2.2) / 2 := by
  rw [Raw.K,P.d_angular _ (tan_other _) hc,P.d_axis _ hu hc,
    Raw.d_symm _ _ c,P.d_axis _ hu (tan_other _)]
  simp [other]

lemma K_angular_ell (hu : Tan z.2 (horizontal u)) (hc : Tan z.2 c) :
    P.raw.K (atH z) (horizontal u) ell c =
      d P.Q ell (z.1,0) * (u ⬝ᵥ c.2.2) / 2 :=
  (P.raw.K_symm ..).trans (P.K_ell_angular hu hc)

lemma K_angular_other (hu : Tan z.2 (horizontal u)) (hc : Tan z.2 c) :
    P.raw.K (atH z) (horizontal u) other c =
      d P.Q other (z.1,0) * (u ⬝ᵥ c.2.2) / 2 :=
  (P.raw.K_symm ..).trans (P.K_other_angular hu hc)

lemma K_ll (hc : Tan z.2 c) : P.raw.K (atH z) ell ell c = 0 := by
  rw [Raw.K,P.d_tangent _ (tan_ell _) hc,P.d_tangent _ (tan_ell _) (tan_ell _),
    d_ell_const P.a_smooth P.a_zero,d_ell_const P.b_smooth P.b_zero]
  simp [Gaussian.inner,axial,crossTerm,ell]

lemma K_ln (hc : Tan z.2 c) : P.raw.K (atH z) ell other c = 0 := by
  rw [Raw.K,P.d_tangent _ (tan_other _) hc,P.d_tangent _ (tan_ell _) hc,
    P.d_tangent _ (tan_ell _) (tan_other _),
    d_ell_const P.a_smooth P.a_zero,d_ell_const P.b_smooth P.b_zero]
  have h : d P.B c (z.1,0) = c.2.1 * d P.B other (z.1,0) := by
    have he : base c = c.1 • base ell + c.2.1 • base other := by
      ext <;> simp [base,ell,other]
    rw [d,he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      show fderiv ℝ P.B (z.1,0) (base ell) = 0 from d_ell_const P.b_smooth P.b_zero _]
    simp [d]
  rw [h]
  simp [Gaussian.inner,axial,crossTerm,ell,other,mul_comm (c.2.1)]

end Block
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
