module

public import NullPenrose.ShearedComplete.AffineCurvature

/-!
# The smooth finite sharpness family and its two traces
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


namespace AffineSphere

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner

structure Profile where
  δ : ℝ
  ε : ℝ
  T : ℝ
  scale : 0 < δ
  slope : |ε| < 1
  time : 0 < T

namespace Profile

variable (P : Profile)

def axis : V3 := Pi.single 2 1

lemma height (x : V3) : x ⬝ᵥ axis = x 2 := by simp [axis]

lemma height_bound {x : V3} (hx : x ∈ S2) : |x 2| ≤ 1 := by
  change x ⬝ᵥ x = 1 at hx
  simp only [dotProduct, Fin.sum_univ_three] at hx
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]

lemma factor_pos {x : V3} (hx : x ∈ S2) : 0 < 1 + P.ε * x 2 := by
  have ha : |P.ε * x 2| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (height_bound hx)) P.slope
  linarith [(abs_lt.mp ha).1]

def family : Family where
  u x := P.δ * (1 + P.ε * x 2)^2
  T := P.T
  smooth := by fun_prop
  pos x hx := mul_pos P.scale (pow_pos (P.factor_pos hx) _)
  time := P.time

abbrev S := P.family.metric

lemma rpos {x : V3} (hx : x ∈ S2) {s : ℝ} (hs : 0 ≤ s) : 0 < r7 P.δ P.ε s (x 2) :=
  P.family.rpos hx hs

/-- A smooth continuation at negative affine times, preserving the full germ on the strip. -/
lemma adjusted :
    ∃ t : Base → ℝ, ContDiff ℝ 4 t ∧ (∀ z, 0 < r7 P.δ P.ε (t z) (z.2 2)) ∧
      (∀ z ∈ tube P.S.T, t =ᶠ[𝓝 z] Prod.fst) := by
  obtain ⟨g,hg,hgpos,-,he⟩ := positive_representative P.S.time.continuous P.S.hT P.family.smooth_r
    (fun z hz => P.family.rpos hz.1 hz.2.1)
  refine ⟨fun z => g z - P.family.u z.2,hg.sub (P.family.smooth.comp contDiff_snd),?_,?_⟩
  · intro z
    change 0 < g z - P.family.u z.2 + P.family.u z.2
    simpa using hgpos z
  intro z hz
  filter_upwards [he z hz] with y hy
  rw [hy,Family.r,add_sub_cancel_right]

def t := P.adjusted.choose

lemma smooth_t : ContDiff ℝ 4 P.t := P.adjusted.choose_spec.1

lemma nonzero (z : Base) : r7 P.δ P.ε (P.t z) (z.2 2) ≠ 0 :=
  (P.adjusted.choose_spec.2.1 z).ne'

lemma nonzero' (z : Base) : P.t z / P.δ + (1 + P.ε * z.2 2)^2 ≠ 0 :=
  r6_ne_of P.scale (P.nonzero z)

lemma germ {z : Base} (hz : z ∈ tube P.S.T) : P.t =ᶠ[𝓝 z] Prod.fst :=
  P.adjusted.choose_spec.2.2 z hz

def W (z : Base) := wx7 P.δ P.ε (P.t z) (z.2 2) • axis

def p (ν : ℝ) (z : Base) := p7 ν P.δ P.ε (P.t z) (z.2 2)

lemma W_smooth : ContDiff ℝ 1 P.W := by
  have ht : ContDiff ℝ 1 P.t := P.smooth_t.of_le (by norm_num)
  unfold W wx7 wx6 Zx6 dlogr6
  have hd := P.scale.ne'
  have hh := P.nonzero'
  fun_prop (disch := intro z; first | exact pow_ne_zero _ (hh z) | exact hh z)

lemma p_cont (ν : ℝ) : Continuous (P.p ν) := by
  have ht := P.smooth_t.continuous
  have hd := P.scale.ne'
  have hh := P.nonzero'
  have hk := P.nonzero
  unfold p p7 p6 P6 r6 divw6 divZ6 lap6 Zsq6 Zx6 r7
  fun_prop (disch := intro z; first | exact hh z | exact pow_ne_zero _ (hh z) |
    exact pow_ne_zero _ (hk z))

end Profile

end AffineSphere

end

end NullPenrose.ShearedFit
