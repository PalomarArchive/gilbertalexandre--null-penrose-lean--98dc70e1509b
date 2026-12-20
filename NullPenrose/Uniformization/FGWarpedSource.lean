module

public import NullPenrose.Uniformization.FGWarpedEinstein


/-!
# Initial expansion and energy conditions from spherical coefficients

The derivative inequalities are sufficient for every future argument
of the Einstein contraction in the outgoing direction.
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

/-- The raw metric gives an affine source whenever its spherical orbits
have positive area. -/
def source (h : ∀ s, 0 ≤ s → 0 < P.Q (s,0)) : Source where
  M := P.raw
  smooth := P.smooth.of_le (by simp)
  split _ hx _ := P.split hx
  spacelike z _ hs w hw hn := by
    rw [P.on_tangent (show Tan z.2 (horizontal w) from hw)]
    have hh : 0 < w ⬝ᵥ w := by simpa using (dotProduct_self_star_pos_iff.mpr hn)
    simpa [crossTerm,Gaussian.inner,horizontal] using mul_pos (h z.1 hs) hh
  affine z _ _ := P.inaffinity z

lemma exists_standard (h : ∀ s, 0 ≤ s → 0 < P.Q (s,0))
    (hz : z.2 ∈ S2) (hs : 0 ≤ z.1) : ∃ u v, P.Standard z u v := by
  obtain ⟨s,x⟩ := z
  change x ∈ S2 at hz
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz
  obtain ⟨⟨u,v⟩,ht⟩ := (P.source h).valid (skyPt (θ,φ),s)
  rw [Source.point_eq hs,pt_skyPt] at ht
  let y := atH (s,nVec θ φ)
  have hu : (Tetrad.standard u v).Valid P.raw y := ht
  have hv := P.split (z := (s,nVec θ φ)) hz
  have re (w : Event) (h₁ : P.raw.g y ell w = 0) (h₂ : P.raw.g y other w = 0) :
      horizontal w.2.2 = w := by
    have h₃ : w.1 = 0 := neg_eq_zero.mp ((hv.hn w).symm.trans h₂)
    have h₄ : w.2.1 = 0 := neg_eq_zero.mp ((hv.hl w).symm.trans h₁)
    conv_rhs => rw [Gaussian.decomp w,h₃,h₄]
    simp
  refine ⟨u.2.2,v.2.2,?_⟩
  rw [Standard,re u hu.lu hu.nu,re v hu.lv hu.nv]
  exact hu

/-- The dominant condition and initial trappedness follow directly
from the radial null Ricci and mixed Einstein inequalities. -/
theorem hypotheses (h : ∀ s, 0 ≤ s → 0 < P.Q (s,0)) (ν : ℝ)
    (h₀ : 0 ≤ d P.Q other (0,0))
    (hc : ∀ s, 0 ≤ s →
      0 ≤ d P.Q ell (s,0)^2 - 2 * P.Q (s,0) * dd P.Q ell ell (s,0))
    (hm : ∀ s, 0 ≤ s →
      0 ≤ 1 + dd P.Q ell other (s,0) + 3 * ν * P.Q (s,0)) :
    (P.source h).Hypotheses ν where
  trapped x hx := by
    obtain ⟨u,v,ht⟩ := P.exists_standard (z := (0,x)) h hx le_rfl
    refine ⟨horizontal u,horizontal v,ht,?_⟩
    change 0 ≤ P.raw.K _ _ _ _ + P.raw.K _ _ _ _
    rw [ht.expansion]
    exact div_nonneg h₀ (h _ le_rfl).le
  dominant z hz hs := by
    obtain ⟨u,v,ht⟩ := P.exists_standard h hz hs
    refine ⟨horizontal u,horizontal v,ht,fun a ha hp hq _ => ?_⟩
    change 0 ≤ P.raw.einstein _ _ _ _ _ _
    rw [ht.einstein ν ha]
    have hQ := h z.1 hs
    refine add_nonneg (mul_nonneg hp ?_) (mul_nonneg hq ?_)
    · field_simp
      linarith [hc z.1 hs]
    · field_simp
      linarith [hm z.1 hs]

end Block
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
