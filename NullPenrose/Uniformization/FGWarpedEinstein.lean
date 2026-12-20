module

public import NullPenrose.Uniformization.FGWarpedCurvature


/-!
# The two null Einstein components of a spherical Gaussian block

Direct evaluation in an orthonormal screen frame cancels the quadratic
first derivative terms from the mixed component. The purely angular
components of the contraction with the outgoing generator vanish.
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

namespace Block
variable (P : Block) {z : Base} {u v x w : V3}

abbrev Standard (P : Block) (z : Base) (u v : V3) :=
  (Tetrad.standard (horizontal u) (horizontal v)).Valid P.raw (atH z)

variable {P}

lemma Standard.angles (h : P.Standard z u v) :
    (u ⬝ᵥ u) = 1 / P.Q (z.1,0) ∧ (u ⬝ᵥ v) = 0 ∧
    (v ⬝ᵥ v) = 1 / P.Q (z.1,0) ∧ P.Q (z.1,0) ≠ 0 := by
  have hu : Tan z.2 (horizontal u) := h.hu
  have hv : Tan z.2 (horizontal v) := h.hv
  have h₁ : P.raw.g (atH z) (horizontal u) (horizontal u) = 1 := h.uu
  have h₂ : P.raw.g (atH z) (horizontal u) (horizontal v) = 0 := h.uv
  have h₃ : P.raw.g (atH z) (horizontal v) (horizontal v) = 1 := h.vv
  rw [P.on_tangent hu] at h₁ h₂
  rw [P.on_tangent hv] at h₃
  simp [crossTerm,horizontal,Gaussian.inner] at h₁ h₂ h₃
  have hn : P.Q (z.1,0) ≠ 0 := left_ne_zero_of_mul_eq_one h₁
  exact ⟨(eq_div_iff hn).mpr ((mul_comm _ _).trans h₁), h₂.resolve_left hn,
    (eq_div_iff hn).mpr ((mul_comm _ _).trans h₃),hn⟩

lemma Standard.einstein_ll (h : P.Standard z u v) (ν : ℝ) :
    P.raw.einstein ν (atH z) (horizontal u) (horizontal v) ell ell =
      - dd P.Q ell ell (z.1,0) / P.Q (z.1,0) +
      d P.Q ell (z.1,0)^2 / (2 * P.Q (z.1,0)^2) := by
  have hu : Tan z.2 (horizontal u) := h.hu
  have hv : Tan z.2 (horizontal v) := h.hv
  obtain ⟨h₁,h₂,h₃,_⟩ := h.angles
  rw [Raw.einstein,Raw.screenRicci,Raw.R_first,Raw.R_skew _ _ _ _ (horizontal u) ell,
    Raw.R_skew _ _ _ _ (horizontal v) ell,
    P.curvature_ll hu hv hu,P.curvature_ll hu hv hv,
    show P.raw.g (atH z) ell ell = 0 from h.ll,dotProduct_comm v u,h₁,h₂,h₃]
  ring

lemma Standard.einstein_ln (h : P.Standard z u v) (ν : ℝ) :
    P.raw.einstein ν (atH z) (horizontal u) (horizontal v) ell other =
      (1 + dd P.Q ell other (z.1,0)) / P.Q (z.1,0) + 3 * ν := by
  have hu : Tan z.2 (horizontal u) := h.hu
  have hv : Tan z.2 (horizontal v) := h.hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.angles
  rw [Raw.screenEinstein _ _ (show P.raw.g (atH z) ell other = -1 from h.ln),
    P.curvature_angular hu hv,P.curvature_ln hu hv hu,P.curvature_ln hu hv hv,
    dotProduct_comm v u,h₁,h₂,h₃]
  field_simp
  ring

lemma Standard.einstein_angular (h : P.Standard z u v) (ν : ℝ)
    (hw : Tan z.2 (horizontal w)) :
    P.raw.einstein ν (atH z) (horizontal u) (horizontal v) ell (horizontal w) = 0 := by
  have hu : Tan z.2 (horizontal u) := h.hu
  have hv : Tan z.2 (horizontal v) := h.hv
  have hs := P.split (z := z) h.hx
  rw [Raw.einstein,Raw.mixedRicci,hs.hl,P.curvature_mixed hu hv hu hw,
    P.curvature_mixed hu hv hv hw,P.curvature_null hu hv hw]
  simp [horizontal]

lemma Standard.einstein (h : P.Standard z u v) (ν : ℝ) {a : Event} (ha : Tan z.2 a) :
    P.raw.einstein ν (atH z) (horizontal u) (horizontal v) ell a =
      a.1 * (- dd P.Q ell ell (z.1,0) / P.Q (z.1,0) +
        d P.Q ell (z.1,0)^2 / (2 * P.Q (z.1,0)^2)) +
      a.2.1 * ((1 + dd P.Q ell other (z.1,0)) / P.Q (z.1,0) + 3 * ν) := by
  rw [Raw.einstein_split,h.einstein_ll,h.einstein_ln,
    h.einstein_angular ν (w := a.2.2) ha,add_zero]

lemma Standard.expansion (h : P.Standard z u v) :
    P.raw.K (atH z) (horizontal u) other (horizontal u) +
    P.raw.K (atH z) (horizontal v) other (horizontal v) =
      d P.Q other (z.1,0) / P.Q (z.1,0) := by
  have hu : Tan z.2 (horizontal u) := h.hu
  have hv : Tan z.2 (horizontal v) := h.hv
  obtain ⟨h₁,_,h₃,_⟩ := h.angles
  rw [P.K_angular_other hu hu,P.K_angular_other hv hv]
  simp only [horizontal,h₁,h₃]
  ring

end Block
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
