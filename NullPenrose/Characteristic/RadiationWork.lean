module

public import NullPenrose.Characteristic.RadiationPrimitive
public import NullPenrose.Characteristic.RadiationDivergence

/-!
# The complete Maxwell work identity

The local Maxwell equation determines the electric density on each complete ray.
The comparison work is the radial derivative of the potential times this density,
up to a pure angular divergence. Neither a charge at infinity nor integrability
of the work is an input.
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

open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential.Unconditional
open Polar FiniteInequality

namespace RN

open NullPenrose.ShearedSkyTransport (divZS)

namespace Radiation

variable (A : Radiation) (S : Complete) {θ : Voltage} (Z : Test θ)

def chargeDensity (ω : Angle) (s : ℝ) := (S.X ω).ρ s * A.electric (s,sky ω)

/-- The electric constraint on the actual affine sheet. -/
structure Closed : Prop where
  initial : Continuous fun ω => A.chargeDensity S ω 0
  ray : ∀ ω, ContinuousOn (A.chargeDensity S ω) (Ici 0)
  derivative : ∀ ω t, 0 < t →
    HasDerivAt (A.chargeDensity S ω) (divZS A.displacement t ω) t

def netCharge := ∫ ω, A.chargeDensity S ω 0 ∂skyProb

variable {A S} (h : A.Regular) (hc : A.Closed S)

include h hc

lemma Closed.work_ray (ω : Angle) :
    IntegrableOn (A.payment S Z ω) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), A.payment S Z ω s) =
      2 * (θ.val * A.chargeDensity S ω 0 -
        ∫ s in Ioi (0:ℝ), divZS (weightedCurrent Z A) s ω) := by
  obtain ⟨C,hC,hb⟩ := h.current_decay
  have hd := Maxwell.div_continuous h.displacement_reg ω trivial
  obtain ⟨hi,he⟩ := Tail.primitive_integral Z ω (hc.ray ω) hd.continuousOn
    (hc.derivative ω) hC (fun s hs => (hb ω s hs.le).2)
  have hf := (h.cancellation Z).1 ω
  have hm : A.payment S Z ω =ᵐ[MeasureTheory.volume.restrict (Ioi 0)]
      fun s => 2 * ((Z.φ₁ s (sky ω) * A.chargeDensity S ω s +
        Z.φ s (sky ω) * divZS A.displacement s ω) -
        divZS (weightedCurrent Z A) s ω) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [payment_eq A S Z ω s (le_of_lt hs), h.divergence Z ω (le_of_lt hs),chargeDensity]
    unfold displacement
    ring
  refine ⟨((hi.sub hf).const_mul _).congr hm.symm,?_⟩
  rw [integral_congr_ae hm,integral_const_mul,integral_sub hi hf,he]

lemma Closed.work_mean :
    HasMean (fun ω => ∫ s in Ioi (0:ℝ), A.payment S Z ω s) (2 * θ.val * A.netCharge S) := by
  have hi := integrable_skyProb hc.initial.continuousOn
  have hv := (h.cancellation Z).2
  have he := funext (fun ω => (hc.work_ray Z h ω).2)
  rw [he]
  refine ⟨((hi.const_mul θ.val).sub hv.1).const_mul 2,?_⟩
  rw [integral_const_mul,integral_sub (hi.const_mul _) hv.1,integral_const_mul,hv.2,netCharge]
  ring

theorem Closed.laws (hd : ∀ ω s, 0 < s → s ∉ (S.X ω).cuts → A.Cone S ω s) :
    A.Laws S Z (A.netCharge S) :=
  ⟨fun ω => (hc.work_ray Z h ω).1,(hc.work_mean Z h).1,(hc.work_mean Z h).2,hd⟩

end Radiation

end RN

end

end NullPenrose.ShearedFit
