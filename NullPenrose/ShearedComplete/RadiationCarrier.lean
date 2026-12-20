module

public import NullPenrose.ShearedComplete.RadiationExcess
public import NullPenrose.ShearedComplete.RadiationAngular

/-!
# The full work-subtracted differential identity through infinity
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


namespace Radiation

variable (A : Radiation) (S : Complete) (h : A.Regular) {θ : Voltage}
  (Z : Test θ) (ω : Angle) {s : ℝ}

def carrier (hl : S.Laws) (hc : S.Slow) : Carrier (A.beam S h Z ω) where
  W s := Turn.vec (Z.angle ω) (S.w ω s)
  Jm s := Turn.vec (Z.angle ω) (S.mixed ω s)
  columns s := Turn.vec (Z.angle ω) (S.columns ω s)
  γ s := Turn.vec (Z.angle ω) (S.γ ω s)
  hγ s _ := by rw [A.beam_M,Turn.vec_P,Complete.γ,Turn.vec_sub]; rfl
  continuous := (vec_continuous _).comp_continuousOn (hl.continuous ω)
  momentum s hs hn i := by
    have hd := Turn.vec_deriv (Z.angle ω) (hl.momentum ω s hs hn) i
    refine hd.congr_deriv ?_
    change Turn.vec (Z.angle ω) ((S.X ω).A s *ᵥ (S.columns ω s + S.connection ω s) -
      P ((S.X ω).M s) (S.mixed ω s)) i = _
    rw [Turn.vec_sub,Pi.sub_apply,A.beam_A,A.beam_M,Turn.vec_P,Turn.vec_P,
      ← Turn.vec_add,Turn.matrix_vec]
    rfl
  decay := by
    have h := ((vec_continuous (Z.angle ω)).tendsto _).comp (hl.decay ω)
    simpa only [Turn.vec,Matrix.mulVec_zero,Function.comp_def] using h
  slow := S.slow_rotated ω hc _


def square (s : ℝ) :=
  let N := A.beam S h Z ω
  sq (Turn.vec (Z.angle ω) (S.connection ω s) - N.ρ s • N.target s) / N.ρ s

lemma carrier_price (hl : S.Laws) (hc : S.Slow) (s : ℝ) :
    sq (P ((A.beam S h Z ω).M s) ((A.carrier S h Z ω hl hc).W s)) /
      (A.beam S h Z ω).ρ s + (A.beam S h Z ω).ρ s * S.e (s,sky ω) = S.price ω s := by
  rw [A.beam_ρ,A.beam_M]
  simp only [Complete.price,Complete.connection,carrier,Turn.vec_P,sq,Turn.vec_norm]

lemma carrier_square (hl : S.Laws) (hc : S.Slow) (s : ℝ) :
    (A.carrier S h Z ω hl hc).square s = A.square S h Z ω s := by
  simp only [Carrier.square,carrier,A.beam_M,Turn.vec_P,square,Complete.connection]




def remainder (s : ℝ) :=
  let N := A.beam S h Z ω
  A.square S h Z ω s + N.dir s + N.optical s + A.excess S h Z ω s

lemma square_nonneg (hs : 0 ≤ s) : 0 ≤ A.square S h Z ω s :=
  div_nonneg (sq_nonnegative _) ((A.beam S h Z ω).ρ_pos hs).le

lemma remainder_nonneg (hs : 0 < s) (he : A.Cone S ω s) :
    0 ≤ A.remainder S h Z ω s :=
  add_nonneg (add_nonneg (add_nonneg (A.square_nonneg S h Z ω hs.le)
    ((A.beam S h Z ω).dir_nonneg hs)) ((A.beam S h Z ω).optical_nonneg hs))
      (A.excess_nonneg S h Z ω he hs)

variable (hl : S.Laws) (hc : S.Slow)

lemma carrier_excess (hs : 0 ≤ s) :
    (A.carrier S h Z ω hl hc).terms s (S.e (s,sky ω)) =
      A.excess S h Z ω s + A.payment S Z ω s := by
  rw [payment,Z.φ_grad ω hs]
  simp only [excess,Beam.excess,Carrier.terms,A.beam_M,A.beam_t,Beam.G,Beam.l,Beam.C,
    Beam.r,A.beam_y]
  unfold active
  exact (sub_add_cancel _ _).symm

lemma carrier_angular (s : ℝ) :
    (A.carrier S h Z ω hl hc).angular s = angular Z S ω s := by
  rw [Carrier.angular,Beam.drift,A.beam_M,Beam.K,Beam.κ,A.beam_y]
  rfl

lemma carrier_diff (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    HasDerivAt (A.carrier S h Z ω hl hc).totalFlux
      (S.price ω s - A.payment S Z ω s - angular Z S ω s -
        A.remainder S h Z ω s) s := by
  refine ((A.carrier S h Z ω hl hc).total_diff hs hn (S.e (s,sky ω))).congr_deriv ?_
  rw [A.carrier_price,A.carrier_excess S h Z ω hl hc hs.le,A.carrier_square,A.carrier_angular,
    remainder]
  ring


def gap := (A.beam S h Z ω).loss + ∫ t in Ioi (0:ℝ), A.remainder S h Z ω t

variable {Q : ℝ}

lemma gap_nonneg (hw : A.Laws S Z Q) : 0 ≤ A.gap S h Z ω := by
  refine add_nonneg (A.beam S h Z ω).loss_nonneg (integral_nonneg_of_ae ?_)
  filter_upwards [(A.beam S h Z ω).domain_ae] with s hs
  exact A.remainder_nonneg S h Z ω hs.1 (hw.cone ω s hs.1 hs.2)

include hl hc in
theorem radial (hw : A.Laws S Z Q) (hi : IntegrableOn (angular Z S ω) (Ioi 0)) :
    IntegrableOn (A.remainder S h Z ω) (Ioi 0) ∧
    S.cost ω - (∫ t in Ioi (0:ℝ), A.payment S Z ω t) -
      (∫ t in Ioi (0:ℝ), angular Z S ω t) =
      (A.beam S h Z ω).operatorFar - (A.beam S h Z ω).loss +
      (1-θ.val^2) * (S.X ω).ρ 0 / (2*Z.a) + A.gap S h Z ω := by
  let G := A.carrier S h Z ω hl hc
  obtain ⟨hr,he⟩ := finite_remainder (S.X ω).finite G.total_cont G.total_tends
    (fun _ => A.carrier_diff S h Z ω hl hc) (((hl.radial ω).sub (hw.smoothWork ω)).sub hi)
    (fun t ht hn => A.remainder_nonneg S h Z ω ht (hw.cone ω t ht hn))
  refine ⟨hr,?_⟩
  rw [G.total_zero] at he
  erw [integral_sub ((hl.radial ω).sub (hw.smoothWork ω)) hi,
    integral_sub (hl.radial ω) (hw.smoothWork ω),A.beam_ρ,
    show (A.beam S h Z ω).θ = θ from rfl,show (A.beam S h Z ω).a = Z.a from rfl] at he
  rw [Complete.cost,he,gap]
  ring

end Radiation

end RN


end

end NullPenrose.ShearedFit
