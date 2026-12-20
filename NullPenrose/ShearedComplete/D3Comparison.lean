module

public import NullPenrose.ShearedComplete.RNRigidity
public import NullPenrose.ShearedComplete.D3Cone

/-!
# Complete-ray comparison in the impact frame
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


namespace Complete

variable (S : Complete) (Z : Test uncharged) (ω : Angle)

/-- The adapted coframe for the uncharged comparison. -/
def beam : Beam where
  θ := uncharged
  a := Z.a
  d := Z.d ω
  H := Z.H ω
  hd := Real.sqrt_nonneg _
  h := by rw [Z.d_sq]; exact Z.domain ω
  X := (S.X ω).rotated (Z.angle ω)
  inner _ := 0
  hi := continuous_const

lemma beam_ρ (s : ℝ) : (S.beam Z ω).ρ s = (S.X ω).ρ s :=
  (S.X ω).rotated_ρ _ s

lemma beam_M (s : ℝ) :
    (S.beam Z ω).M s = Turn.matrix (Z.angle ω) ((S.X ω).M s) :=
  (S.X ω).rotated_M _ s

lemma beam_A (s : ℝ) :
    (S.beam Z ω).A s = Turn.matrix (Z.angle ω) ((S.X ω).A s) :=
  (S.X ω).rotated_A _ s

lemma beam_y : (S.beam Z ω).y = Z.y (sky ω) := Z.d_sq ω
lemma beam_c : (S.beam Z ω).c = c uncharged Z.a (Z.y (sky ω)) := by
  rw [Beam.c,S.beam_y]; rfl

lemma beam_L : (S.beam Z ω).L = Lker uncharged Z.a (Z.y (sky ω)) := by
  rw [Beam.L,S.beam_y]; rfl

def Slow : Prop := ∀ ω i, Tendsto (fun t => S.columns ω t i / t) atTop (𝓝 0)


lemma slow_rotated (hc : S.Slow) (a : ℝ) (i : Fin 2) :
    Tendsto (fun t => Turn.vec a (S.columns ω t) i / t) atTop (𝓝 0) := by
  fin_cases i
  · have ht := ((hc ω 0).const_mul (cos a)).add ((hc ω 1).const_mul (sin a))
    rw [mul_zero,mul_zero,zero_add] at ht
    refine ht.congr' ?_
    filter_upwards with t
    simp only [Fin.zero_eta,Turn.vec_zero]
    ring
  · have ht := ((hc ω 0).const_mul (-sin a)).add ((hc ω 1).const_mul (cos a))
    rw [mul_zero,mul_zero,zero_add] at ht
    refine ht.congr' ?_
    filter_upwards with t
    simp only [Fin.mk_one,Turn.vec_one]
    ring

def carrier (hl : S.Laws) (hc : S.Slow) : Carrier (S.beam Z ω) where
  W s := Turn.vec (Z.angle ω) (S.w ω s)
  Jm s := Turn.vec (Z.angle ω) (S.mixed ω s)
  columns s := Turn.vec (Z.angle ω) (S.columns ω s)
  γ s := Turn.vec (Z.angle ω) (S.γ ω s)
  hγ s _ := by rw [S.beam_M,Turn.vec_P,γ,Turn.vec_sub]; rfl
  continuous := (vec_continuous _).comp_continuousOn (hl.continuous ω)
  momentum s hs hn i := by
    have hd := Turn.vec_deriv (Z.angle ω) (hl.momentum ω s hs hn) i
    refine hd.congr_deriv ?_
    change Turn.vec (Z.angle ω) ((S.X ω).A s *ᵥ (S.columns ω s + S.connection ω s) -
      P ((S.X ω).M s) (S.mixed ω s)) i = _
    rw [Turn.vec_sub,Pi.sub_apply,S.beam_A,S.beam_M,Turn.vec_P,Turn.vec_P,
      ← Turn.vec_add,Turn.matrix_vec]
    rfl
  decay := by
    have h := ((vec_continuous (Z.angle ω)).tendsto _).comp (hl.decay ω)
    simpa only [Turn.vec,Matrix.mulVec_zero,Function.comp_def] using h
  slow := S.slow_rotated ω hc _


def square (s : ℝ) :=
  let N := S.beam Z ω
  sq (Turn.vec (Z.angle ω) (S.connection ω s) - N.ρ s • N.target s) / N.ρ s

def angular (s : ℝ) :=
  (S.beam Z ω).drift s (Turn.vec (Z.angle ω) (S.columns ω s) 0)

def matter (s : ℝ) :=
  let N := S.beam Z ω
  source (N.M s) (Turn.vec (Z.angle ω) (S.mixed ω s)) (N.Uvec s)
    ((S.X ω).j s) (S.e (s,sky ω)) (N.F s) (N.π₀ s)

def optical (s : ℝ) :=
  let N := S.beam Z ω
  N.dir s + N.optical s

def remainder (s : ℝ) := S.square Z ω s + S.optical Z ω s + S.matter Z ω s

def gap := (S.beam Z ω).loss + ∫ s in Ioi (0:ℝ), S.remainder Z ω s

def area := Real.sqrt (∫ ω, (S.X ω).ρ 0 ∂skyProb)

def lower (ω : Angle) := (S.X ω).ρ 0 * S.p (sky ω)

def energy := ((∫ ω, (S.X ω).u ∂skyProb) + (∫ ω, S.cost ω ∂skyProb) +
  (∫ ω, S.lower ω ∂skyProb)) / 2

structure Matched (S : Complete) (Z : Test uncharged) (ζ : ℂ) : Prop where
  fit : (∫ ω, c uncharged Z.a (Z.y (sky ω)) ∂skyProb) = mean S.u
  plus : ∀ ω, (S.beam Z ω).ζ = ζ


variable {s : ℝ}

lemma matter_nonneg (hl : S.Laws) (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    0 ≤ S.matter Z ω s :=
  (S.cone_rotated hl ω (Z.angle ω) hs hn).source_nonneg _ _ ((S.beam Z ω).F_pos hs)

lemma remainder_nonneg (hl : S.Laws) (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    0 ≤ S.remainder Z ω s :=
  add_nonneg (add_nonneg
    (div_nonneg (sq_nonnegative _) ((S.beam Z ω).ρ_pos hs.le).le)
    (add_nonneg ((S.beam Z ω).dir_nonneg hs) ((S.beam Z ω).optical_nonneg hs)))
      (S.matter_nonneg Z ω hl hs hn)

lemma gap_nonneg (hl : S.Laws) : 0 ≤ S.gap Z ω := by
  refine add_nonneg (S.beam Z ω).loss_nonneg (integral_nonneg_of_ae ?_)
  filter_upwards [(S.beam Z ω).domain_ae] with t ht using S.remainder_nonneg Z ω hl ht.1 ht.2


lemma beam_t (s : ℝ) : (S.beam Z ω).t s = 0 := by
  rw [Beam.t]; split <;> rfl

lemma beam_q (s : ℝ) : (S.beam Z ω).q s = 0 := by
  simp [Beam.q,qY,q₀,beam,charge,uncharged]

lemma beam_C (s : ℝ) : (S.beam Z ω).C s = 0 := by
  simp [Beam.C,C₀,beam,charge,uncharged]

lemma carrier_price (hl : S.Laws) (hc : S.Slow) (s : ℝ) :
    sq (P ((S.beam Z ω).M s) ((S.carrier Z ω hl hc).W s)) /
      (S.beam Z ω).ρ s + (S.beam Z ω).ρ s * S.e (s,sky ω) = S.price ω s := by
  rw [S.beam_ρ,S.beam_M]
  simp only [price,connection,carrier,Turn.vec_P,sq,Turn.vec_norm]

lemma carrier_square (hl : S.Laws) (hc : S.Slow) (s : ℝ) :
    (S.carrier Z ω hl hc).square s = S.square Z ω s := by
  simp only [Carrier.square,carrier,S.beam_M,Turn.vec_P,square,connection]

lemma carrier_terms (hl : S.Laws) (hc : S.Slow) (hs : 0 < s) :
    (S.carrier Z ω hl hc).terms s (S.e (s,sky ω)) = S.matter Z ω s := by
  rw [Carrier.terms,S.beam_t,S.beam_q,S.beam_C,source_eq _ _ _ _ _ _ _ _
    ((S.beam Z ω).F_pos hs)]
  rfl


lemma carrier_diff (hl : S.Laws) (hc : S.Slow) (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    HasDerivAt (S.carrier Z ω hl hc).totalFlux
      (S.price ω s - S.angular Z ω s - S.remainder Z ω s) s := by
  refine ((S.carrier Z ω hl hc).total_diff hs hn (S.e (s,sky ω))).congr_deriv ?_
  rw [S.carrier_price,S.carrier_terms Z ω hl hc hs,S.carrier_square]
  rw [show (S.carrier Z ω hl hc).angular s = S.angular Z ω s from rfl,remainder,optical]
  ring

/-- The angular term will be canceled on the sky. For each fixed generator
the positive remainder is integrable by its own primitive, even across the
finitely many interfaces. -/
theorem radial (hl : S.Laws) (hc : S.Slow) (hi : IntegrableOn (S.angular Z ω) (Ioi 0)) :
    IntegrableOn (S.remainder Z ω) (Ioi 0) ∧
    S.cost ω - (∫ t in Ioi (0:ℝ), S.angular Z ω t) =
      (S.beam Z ω).operatorFar - (S.beam Z ω).loss +
      (S.X ω).ρ 0 / (2*Z.a) + S.gap Z ω := by
  let G := S.carrier Z ω hl hc
  obtain ⟨hr,he⟩ := finite_remainder (S.X ω).finite G.total_cont G.total_tends
    (fun _ => S.carrier_diff Z ω hl hc) ((hl.radial ω).sub hi)
    (fun _ => S.remainder_nonneg Z ω hl)
  refine ⟨hr,?_⟩
  rw [G.total_zero,integral_sub (hl.radial ω) hi,S.beam_ρ,
    show (S.beam Z ω).θ.val = 0 from rfl,show (S.beam Z ω).a = Z.a from rfl] at he
  rw [cost,he,gap]
  ring

end Complete

end RN


end

end NullPenrose.ShearedFit
