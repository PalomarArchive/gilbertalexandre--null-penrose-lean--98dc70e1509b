module

public import NullPenrose.ShearedComplete.RNWork

public import NullPenrose.ShearedComplete.MaxwellGauss

/-!
# The subcritical Reissner–Nordström voltage is an admissible test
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
open Polar FiniteInequality


namespace RN

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

theorem regular_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set V3} {ψ : ℝ → V3 → E} {r : ℝ → ℝ} (hr : Continuous r)
    (hs : ∀ s, ∀ x ∈ U, ContDiffAt ℝ 2 (uncurry ψ) (r s,x)) :
    Regular U (fun s => ψ (r s)) := by
  let p (z : V3 × ℝ) := (r z.2,z.1)
  have hp : Continuous p := (hr.comp continuous_snd).prodMk continuous_fst
  refine ⟨fun z hz => ((hs z.2 _ hz.1).continuousAt.comp (f := p) hp.continuousAt).continuousWithinAt,
    fun s x hx => ?_, fun z hz => ?_⟩
  · exact ((hs s x hx).differentiableAt (by norm_num)).comp x
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  · have hψ : ContDiffAt ℝ 2
        (uncurry fun z : Screen.Base => ψ z.1) (p z,(p z).2) :=
      (hs z.2 _ hz.1).comp (f := fun q : Screen.Base × V3 => (q.1.1,q.2)) (p z,(p z).2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hψ' : ContDiffAt ℝ 1 (fun u : Screen.Base => fderiv ℝ (ψ u.1) u.2) (p z) :=
      hψ.fderiv contDiffAt_snd (by norm_num)
    exact (hψ'.continuousAt.comp hp.continuousAt).continuousWithinAt

variable {θ : Voltage} (Z : Test θ)

def domain := {x : V3 | Z.y x < limit2 θ Z.a}

def potential (s : ℝ) := Z.φ (max s 0)

theorem φ_regular : Regular (domain Z) (potential Z) := by
  refine regular_of_smooth (ψ := Z.φ) (continuous_id'.max continuous_const) ?_
  intro s x hx
  have h : Sub θ Z.a (Z.y x) := ⟨Z.ha,dot_self_nonneg' _,hx⟩
  have hr : ContDiffAt ℝ 2 (fun z : Screen.Base => Z.radius z.1 z.2) (max s 0,x) :=
    (h.smooth_R (le_max_right s 0)).comp (f := fun z : Screen.Base => (Z.a,Z.y z.2,z.1)) (max s 0,x)
      (contDiffAt_const.prodMk ((Z.smooth_y.comp contDiff_snd).contDiffAt.prodMk contDiffAt_fst))
  exact contDiffAt_const.div hr (h.pos (le_max_right s 0)).ne'

theorem voltage_weight : Weight (domain Z) (potential Z) Z.φ₁ θ.val := by
  have hx (ω : Angle) : sky ω ∈ S2 := nVec_dot_self _ _
  refine ⟨fun ω => Z.smooth_y.continuous.continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (Z.domain ω).lt),φ_regular Z,?_,?_,?_,?_,?_⟩
  · intro x hu
    have h : Sub θ Z.a (Z.y x) := ⟨Z.ha,dot_self_nonneg' _,hu⟩
    simp only [potential,max_self,Test.φ,Test.radius,charge,h.R_zero]
    field_simp [Z.ha.ne']
  · intro ω s hs
    refine (Z.φ_deriv hs.le (hx ω)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    simp only [potential,max_eq_left (le_of_lt ht)]
  · intro ω s hs
    have hr : ContinuousAt (fun u => Z.radius u (sky ω)) s :=
      (Z.smooth_radius hs (hx ω)).continuousAt.comp (f := fun u => (u,sky ω))
        (continuousAt_id.prodMk_nhds continuousAt_const)
    have h := Z.domain ω
    have hd : ContinuousAt (fun u => D θ Z.a (Z.y (sky ω)) (Z.radius u (sky ω))) s :=
      (h.range.smooth_D (h.above hs).le).continuousAt.comp
        (f := fun u => (Z.a,Z.y (sky ω),Z.radius u (sky ω)))
        (continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds hr))
    exact ((continuousAt_const.div (hr.pow 2) (pow_ne_zero 2 (h.pos hs).ne')).mul hd).continuousWithinAt
  · intro ω
    exact integrableOn_Ioi_deriv_of_nonneg' (fun _ hs => Z.φ_deriv hs (hx ω))
      (fun _ hs => Z.φ₁_nonneg hs.le (hx ω)) (Z.φ_tendsto (hx ω))
  · intro ω s hs
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun _ hu => Z.φ_deriv (hs.trans hu) (hx ω))
      (fun _ hu => Z.φ₁_nonneg (hs.trans hu.le) (hx ω)) (Z.φ_tendsto (hx ω)),
      zero_sub,potential,max_eq_left hs]

end Maxwell

end RN


end

end NullPenrose.ShearedFit
