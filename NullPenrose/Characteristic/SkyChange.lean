module

public import NullPenrose.Characteristic.SkyAmbient

/-!
# Change of observer for the geometric energy

The cosmological integral has weight three under the affine and sky
changes. Combining it with the transformed interior and exterior
costs yields the Lorentz pairing of the computed graph aspect.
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

open FittedMomentumCone

namespace Observer

variable (O : Observer) (S : Physical) (η : ℝ × ℝ)

lemma area_density {s : ℝ} (hs : s ∈ Icc 0 ((O.physical S).X η).T) :
    (O.physical S).q (s,n η) =
      O.factor η ^ 2 * S.q (s/O.factor η,n (O.source η)) := by
  have h := O.segment S.toPolar η hs
  have he : ((O.physical S).X η).r s =
      O.factor η * (S.X (O.source η)).r (s/O.factor η) := O.ray_r S.toPolar η s
  unfold n
  rw [(O.physical S).q_eq η hs, he, S.q_eq _ h, mul_pow]

lemma volume_integral :
    (∫ s in (0:ℝ)..(O.physical S).T (n η), (O.physical S).q (s,n η)) =
    O.factor η ^ 3 * ∫ s in (0:ℝ)..S.T (n (O.source η)), S.q (s,n (O.source η)) := by
  rw [← rescale_integral (O.pos η) _ (fun s => S.q (s,n (O.source η))), ← O.cut S η]
  refine intervalIntegral.integral_congr ?_
  have hg : (O.physical S).T (n η) = ((O.physical S).X η).T :=
    ((O.physical S).graph η).symm
  rw [hg, uIcc_of_le ((O.physical S).X η).hT.le]
  exact fun _ hs => O.area_density S η hs

lemma volume :
    (O.physical S).volumeDensity (n η) =
      O.factor η ^ 3 * S.volumeDensity (n (O.source η)) := by
  rw [Physical.volumeDensity, Physical.volumeDensity, O.volume_integral, O.cut,
    O.delay, ← mul_add, mul_pow]
  ring

def price (ν : ℝ) (x : V3) : ℝ :=
  O.f x * (S.generator ν x - S.u x + O.b x ⬝ᵥ (tgrad S.u x - S.fitted.residual x) +
    S.u x * (O.b x ⬝ᵥ O.b x)) + S.u x / O.f x

lemma price_eq (ν : ℝ) :
    O.price S ν (n η) = pairedCost S.fitted_smooth ν O.v O.t η.1 η.2 := by
  rw [price, Physical.generator, S.ambient_price_eq, pairedCost,
    S.datum_price η, S.datum_volume η]
  rfl

theorem generator (ν : ℝ) :
    (O.physical S).generator ν (n η) / O.factor η ^ 2 =
      O.price S ν (n (O.source η)) := by
  rw [Physical.generator, O.volume, (O.physical S).ambient_price_eq, O.ray_energy, price,
    Physical.generator, S.ambient_price_eq]
  change _ = O.factor η * _ + _ / O.factor η
  have hf := O.pos η
  field_simp
  ring

lemma y_preimage {x : V3} (hx : x ⬝ᵥ x = 1) :
    ∃ η : ℝ × ℝ, O.y x = n η ∧ n (O.source η) = x := by
  obtain ⟨η, _, he⟩ := ShearedComplete.exists_skyDomain_nVec (O.yp hx)
  have hη : O.y x = n η := he.symm
  exact ⟨η,hη,by rw [← O.x_eq, ← hη, O.xy hx]⟩

lemma change_variables {F : V3 → ℝ} (hF : Continuous F) (G : V3 → ℝ)
    (h : ∀ η, F (n η) / O.factor η ^ 2 = G (n (O.source η))) :
    (∫ η, F (n η) ∂skyProb) = ∫ ω, G (n ω) ∂skyProb := by
  have he : (∫ ω, F (O.y (n ω)) / O.f (n ω) ^ 2 ∂skyProb) =
      ∫ η, F (n η) ∂skyProb :=
    Boost.integral_comp_act_continuous O.unit O.t hF
  rw [← he]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  obtain ⟨η, hy, hx⟩ := O.y_preimage (n_unit ω)
  dsimp only
  rw [hy, ← hx]
  exact h η

theorem area_invariant : (O.physical S).aC = S.aC := by
  rw [(O.physical S).area_eq, S.area_eq]
  congr 1
  refine O.change_variables (F := fun x => (O.physical S).q (0,x))
    ((O.physical S).q_C2.continuous.comp (continuous_const.prodMk continuous_id))
    (fun x => S.q (0,x)) ?_
  intro η
  rw [O.area_density S η ⟨le_rfl, ((O.physical S).X η).hT.le⟩,
    zero_div, mul_div_cancel_left₀ _ (pow_ne_zero _ (O.pos η).ne')]

theorem measured_energy (ν : ℝ) :
    (O.physical S).fitted.fixedEnergy ν =
      SkyMomentum.pair O.v O.t (S.fitted.measured ν) / 2 := by
  rw [(O.physical S).fixed_generator, paired_balance S.fitted_smooth ν O.unit,
    O.change_variables ((O.physical S).generator_cont ν) (O.price S ν)
      (fun η => O.generator S η ν)]
  exact congrArg (fun z : ℝ => z / 2)
    (integral_congr_ae (Eventually.of_forall fun ω => O.price_eq S ω ν))

end Observer

end

end NullPenrose.ShearedFit
