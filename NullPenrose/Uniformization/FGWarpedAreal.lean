module

public import NullPenrose.Uniformization.FGWarpedCharges


/-!
# The outgoing areal chart of a spherical layer

At each sheet point the change from the affine coordinate to the areal
one has a triangular derivative with unit determinant. The inverse
function theorem gives a genuine local ambient transition.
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


/-- A local C² coordinate expression can be used as a global ambient
map without changing it on a smaller neighborhood. -/
lemma extension {f : Pair → Pair} {p : Pair} (hf : ContDiffAt ℝ 2 f p) :
    ∃ g : Pair → Pair, ContDiff ℝ 2 g ∧ g =ᶠ[𝓝 p] f := by
  let U := {q | ContDiffAt ℝ 2 f q}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun q h =>
    (show ContDiffAt ℝ 2 f q from h).eventually (by simp)
  obtain ⟨D,hD,hp,hD'⟩ := exists_compact_between (isCompact_singleton (x := p))
    hU (singleton_subset_iff.mpr hf)
  obtain ⟨C,hC,hc,hC'⟩ := exists_compact_between (isCompact_singleton (x := p))
    isOpen_interior hp
  obtain ⟨χ,hχ,_,he,h₁⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 2) isOpen_interior hC.isClosed hC'
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr fun y => ?_,?_⟩
  · by_cases hy : y ∈ D
    · exact (hχ.contDiffAt (x := y)).smul (hD' hy)
    refine (contDiffAt_const (c := (0:Pair))).congr_of_eventuallyEq ?_
    filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hy] with q hq
    have hz : χ q = 0 := by
      apply Function.notMem_support.mp
      rw [he]
      exact fun h => hq (interior_subset h)
    change χ q • f q = 0
    rw [hz,zero_smul]
  · filter_upwards [isOpen_interior.mem_nhds (hc (mem_singleton p))] with q hq
    change χ q • f q = f q
    rw [(h₁ q).mp (interior_subset hq),one_smul]

def triangular (c : ℝ) : Pair ≃L[ℝ] Pair where
  toFun v := (v.1-c*v.2,v.2)
  invFun v := (v.1+c*v.2,v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext <;> simp; ring
  map_smul' r v := by ext <;> simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace Mass

variable (P : Mass)

def forward (p : Pair) := (P.radius p,p.2)

lemma forward_smooth : ContDiff ℝ ∞ P.forward := P.radius_smooth.prodMk contDiff_snd

lemma forward_d (p v : Pair) :
    fderiv ℝ P.forward p v =
      ((1 - p.2 * deriv P.potential (P.a+p.1) / 2) * v.1 -
        P.potential (P.a+p.1)/2 * v.2,v.2) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hf := ((P.potential_smooth.differentiable (by simp) (P.a+p.1)).hasDerivAt).comp_hasFDerivAt p
    (hx.const_add P.a)
  have hr := (hx.const_add P.a).sub ((hy.mul hf).mul_const (2:ℝ)⁻¹)
  rw [show fderiv ℝ P.forward p = _ from (hr.prodMk hy).fderiv]
  ext <;> simp; ring

lemma inverse (s : ℝ) :
    ∃ g : Pair → Pair, ContDiffAt ℝ 2 g (P.a+s,0) ∧
      g (P.a+s,0) = (s,0) ∧ ∀ᶠ p in 𝓝 (P.a+s,0), P.forward (g p) = p := by
  let L := triangular (P.potential (P.a+s)/2)
  have he : fderiv ℝ P.forward (s,0) = (L : Pair →L[ℝ] Pair) := by
    refine ContinuousLinearMap.ext (fun v => ?_)
    rw [P.forward_d]
    change _ = (v.1 - P.potential (P.a+s)/2*v.2,v.2)
    simp
  have hd : HasFDerivAt P.forward (L : Pair →L[ℝ] Pair) (s,0) :=
    he ▸ (P.forward_smooth.differentiable (by simp) _).hasFDerivAt
  have hc : ContDiffAt ℝ 2 P.forward (s,0) := P.forward_smooth.contDiffAt.of_le (by simp)
  have hf := hc.hasStrictFDerivAt hd (by norm_num)
  rw [show (P.a+s,(0:ℝ)) = P.forward (s,0) by simp [forward,radius_sheet]]
  exact ⟨_,hc.to_localInverse hd (by norm_num),hf.eventually_left_inverse.self_of_nhds,
    hf.eventually_right_inverse⟩

/-- Metric in areal radius and retarded time, before eliminating the
cross term by the static time coordinate. -/
lemma ef_metric (y a b : Event) :
    let r := P.radius (base y)
    let R := fderiv ℝ P.forward (base y)
    P.source.M.g y a b =
      -(R (base a)).1 * b.2.1 - a.2.1 * (R (base b)).1 -
      P.potential r * a.2.1 * b.2.1 + r^2 * hpair y a b := by
  dsimp only
  change P.block.raw.g y a b = _
  rw [P.block.raw_eq,P.forward_d,P.forward_d]
  simp only [block,axial,crossTerm,base]
  ring

end Mass
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
