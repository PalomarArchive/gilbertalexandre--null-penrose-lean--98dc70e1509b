module

public import NullPenrose.Characteristic.GaugeArea
public import NullPenrose.Characteristic.GaugeAdmissible
public import NullPenrose.Uniformization.FGMatchedBoundary

/-!
# Clock of an affine Gaussian source

When the original longitudinal coordinate already parametrizes affinely,
last-cut normalization changes it by an angle-dependent positive constant.
Differentiate this identity on the open strip to compute the induced
angular tilt of the null pair.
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

variable {I : Input} {z : Base}

def IsAffine (I : Input) := ∀ x ∈ tube I.endTime, I.M.inaffinity x = 0

lemma lapse_radial (ha : IsAffine I) (hz : z ∈ tube I.A.screen.T) : ShearedFit.radial I.α z = 0 := by
  have h := Input.accel_eq hz
  rw [ha _ (Input.old_mem hz),zero_mul,zero_add] at h
  exact h

def speed (I : Input) (x : V3) := I.α (0,x)

lemma speed_C5 (I : Input) : ContDiff ℝ 5 (speed I) :=
  I.α_C5.comp (contDiff_const.prodMk contDiff_id)

lemma speed_pos (I : Input) (x : V3) : 0 < speed I x := I.α_pos _

def dilation (I : Input) (x : V3) := (speed I x)⁻¹

lemma dilation_C5 (I : Input) : ContDiff ℝ 5 (dilation I) :=
  (speed_C5 I).inv fun x => (speed_pos I x).ne'

lemma dilation_pos (I : Input) (x : V3) : 0 < dilation I x := inv_pos.mpr (speed_pos I x)

private lemma equal {f g : ℝ → ℝ} {s T : ℝ} (ht : 0 < T) (hs : s ∈ Icc 0 T)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (h : f 0 = g 0)
    (hd : ∀ r ∈ Icc 0 T, deriv f r = deriv g r) : f s = g s := by
  refine eq_of_derivWithin_eq hf.differentiableOn hg.differentiableOn ?_ h s hs
  intro t ht'
  have hx := Ico_subset_Icc_self ht'
  have he := uniqueDiffOn_Icc ht t hx
  rw [DifferentiableAt.derivWithin (hf t) he,DifferentiableAt.derivWithin (hg t) he]
  exact hd _ hx

lemma lapse_eq (ha : IsAffine I) (hz : z ∈ tube I.A.screen.T) : I.α z = speed I z.2 := by
  have hd := I.α_C5.differentiable (by norm_num)
  refine equal (f := fun t => I.α (t,z.2)) (g := fun _ => speed I z.2)
    (I.A.screen.hT _ hz.1) hz.2 (hd.comp (differentiable_id.prodMk (differentiable_const _)))
    (differentiable_const _) rfl ?_
  intro t ht
  rw [(radial_deriv (hd (t,z.2))).deriv,deriv_const]
  exact lapse_radial ha (z := (t,z.2)) ⟨hz.1,ht⟩

lemma time_eq (ha : IsAffine I) (hz : z ∈ tube I.A.screen.T) :
    I.τ z = z.1 * speed I z.2 := by
  have hd := I.τ_C5.differentiable (by norm_num)
  refine equal (f := fun t => I.τ (t,z.2)) (g := fun t => t * speed I z.2)
    (I.A.screen.hT _ hz.1) hz.2 (hd.comp (differentiable_id.prodMk (differentiable_const _)))
    (differentiable_id.mul_const _) ?_ ?_
  · rw [zero_mul]
    exact I.A.clock.lapse.old_zero _
  intro t ht
  rw [(radial_deriv (hd (t,z.2))).deriv,I.τ_rate,lapse_eq ha (z := (t,z.2)) ⟨hz.1,ht⟩]
  simp

lemma backShift_dot (I : Input) {x v : V3} (hv : v ⬝ᵥ x = 0) :
    backShift (dilation I) x ⬝ᵥ v = fderiv ℝ (speed I) x v / speed I x := by
  have hn := (speed_pos I x).ne'
  have hd := (speed_C5 I).differentiable (by norm_num) x
  rw [backShift,smul_dotProduct,smul_eq_mul,tgrad_dot_tan hv,dilation]
  change -((speed I x)⁻¹)⁻¹ * fderiv ℝ (fun y => (speed I y)⁻¹) x v = _
  rw [show (fun y => (speed I y)⁻¹) = ((fun t : ℝ => t⁻¹) ∘ speed I) from rfl,
    fderiv_comp x (((hasDerivAt_inv hn).differentiableAt)) hd,fderiv_inv]
  simp
  field_simp

lemma β_eq (ha : IsAffine I) (hz : z ∈ tube I.A.screen.T) (ht : z.1 < I.A.screen.T z.2)
    {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    I.β z v = I.τ z * (backShift (dilation I) z.2 ⬝ᵥ v) := by
  obtain ⟨f,hf,hd,hs⟩ := sphere_deriv hz.1 hv
  have hτ := (I.τ_C5.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℝ) z.1).prodMk hd) (by rw [hf])
  have hα := ((speed_C5 I).differentiable (by norm_num) z.2).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd hf.symm
  have hl : ∀ᶠ t in 𝓝 0, z.1 < I.A.screen.T (f t) :=
    (I.A.screen.time.continuous.continuousAt.comp hd.continuousAt).eventually
      (lt_mem_nhds (by simpa [hf]))
  have he : (I.τ ∘ fun t => (z.1,f t)) =ᶠ[𝓝 0] fun t => z.1 * ((speed I ∘ f) t) := by
    filter_upwards [hs,hl] with t hs' ht'
    exact time_eq ha (z := (z.1,f t)) ⟨hs',hz.2.1,ht'.le⟩
  have hh := hτ.unique ((hα.const_mul z.1).congr_of_eventuallyEq he)
  rw [Input.β,hh,time_eq ha hz,backShift_dot I hv]
  field_simp [(speed_pos I z.2).ne']

lemma last_time (ha : IsAffine I) {x : V3} (hx : x ∈ S2) :
    I.endTime (I.φ x) = (I.A.screen.T x) * speed I x := by
  rw [← I.cut _ hx]
  have he : I.τ (I.A.screen.T x,x) = I.A.T x :=
    congrArg Prod.fst (I.A.clock.final x)
  exact he.symm.trans (time_eq ha (z := (I.A.screen.T x,x)) ⟨hx,(I.A.screen.hT _ hx).le,le_rfl⟩)

end GaussianEnd

end NullPenrose.Uniformization.FG
end
