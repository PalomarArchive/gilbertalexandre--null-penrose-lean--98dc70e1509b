module

public import NullPenrose.ShearedComplete.CutWeight

/-!
# # An angle-independent reserve for radial charge compensation

Concavity gives ρ ≥ s². Thus a reserve of (1−χ) C²/s² in the
price, rather than a weight depending on the geometry, suffices to
pay for every retained electric density of modulus at most C.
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


namespace Radiation.Cut

lemma growth (X : D3Ray) {s : ℝ} (hs : 0 ≤ s) : s^2 ≤ X.ρ s := by
  have h := finite_nonincreasing X.finite hs
    (g := fun x => x - X.r x) (f := fun x => 1-X.slope x)
    (continuousOn_id.sub (X.continuousOn_r.mono Icc_subset_Ici_self))
    (fun x hh hn => (hasDerivAt_id' x).sub (X.r_diff hh.1 hn))
    (fun _ hh _ => sub_nonpos.mpr (X.slope_ge hh.1.le))
  rw [← X.r_sq hs]
  exact pow_le_pow_left₀ hs (by linarith [X.r_pos le_rfl]) 2

def reserve (T C s : ℝ) := (1-factor T s)*C^2/s^2

lemma reserve_nonneg (T C s : ℝ) : 0 ≤ reserve T C s :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (factor_mem _ _).2) (sq_nonneg _)) (sq_nonneg _)

lemma reserve_zero {T s : ℝ} (hs : s ≤ T) (C : ℝ) : reserve T C s = 0 := by
  rw [reserve,factor_one hs,sub_self,zero_mul,zero_div]


lemma payment_bound {T : ℝ} (hT : 0 < T) (C : ℝ) :
    IntegrableOn (reserve T C) (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), reserve T C s) ≤ C^2/T := by
  obtain ⟨hi,he⟩ := FiniteInequality.integral_Ioi_shift_inv_pow 0 (T := T) (u := 0)
    (by simpa using hT)
  simp only [add_zero,zero_add,Nat.cast_zero,one_mul,pow_one] at hi he
  let g (s : ℝ) := C^2*(1/s^2)
  have hg : IntegrableOn g (Ioi T) := hi.const_mul (C^2)
  have hgi : Integrable (indicator (Ioi T) g) :=
    integrable_indicator_iff measurableSet_Ioi |>.mpr hg
  have hb (s : ℝ) : reserve T C s ≤ indicator (Ioi T) g s := by
    rcases le_or_gt s T with hs|hs
    · rw [reserve_zero hs,indicator_of_notMem (notMem_Ioi.mpr hs)]
    rw [indicator_of_mem hs,reserve,show g s = C^2 / s^2 by simp [g,div_eq_mul_inv]]
    gcongr
    have := (factor_mem T s).1
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  have hr : Measurable (reserve T C) := by
    have hc := (factor_smooth T).continuous.measurable
    unfold reserve
    fun_prop
  have h : IntegrableOn (reserve T C) (Ioi 0) :=
    (hgi.integrableOn).mono' hr.aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (reserve_nonneg _ _ _)]; exact hb s)

  refine ⟨h,(integral_mono h hgi.integrableOn hb).trans ?_⟩
  rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hT.le)]
  simp only [g,integral_const_mul,he]
  exact le_of_eq (by ring)


def area (S : D3Smooth) (z : Base) : ℝ := Screen.det z.2 (S.B.C S.u z.1 z.2)

def augment (S : D3Smooth) (T C : ℝ) : D3Smooth :=
  { S with e := fun z => S.e z + reserve T C z.1 / area S z }

variable (S : D3Smooth) (T C : ℝ) (ω : Angle) {s : ℝ}

lemma area_eq (hs : 0 ≤ s) : area S (s,sky ω) = (S.X ω).ρ s := by
  rw [area,← (S.X ω).M_det]
  exact Screen.det_eq (axes_frame ω) (S.realize ω s hs)

lemma added (hs : 0 ≤ s) :
    (augment S T C).e (s,sky ω) = S.e (s,sky ω) + reserve T C s / (S.X ω).ρ s := by
  simp only [augment,area_eq S ω hs]

lemma price (hs : 0 ≤ s) :
    (augment S T C).toComplete.price ω s = S.toComplete.price ω s + reserve T C s := by
  rw [Complete.price,added S T C ω hs,Complete.price]
  change _ + (S.X ω).ρ s * (_ + _ / (S.X ω).ρ s) = _
  rw [mul_add,mul_div_cancel₀ _ ((S.X ω).ρ_pos hs).ne',← add_assoc]
  rfl


variable {S T}

lemma price_ae :
    (augment S T C).toComplete.price ω =ᵐ[MeasureTheory.volume.restrict (Ioi 0)]
      S.toComplete.price ω + reserve T C := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact price S T C ω (le_of_lt ht)

lemma cost (hl : S.toComplete.Laws) (hT : 0 < T) :
    (augment S T C).toComplete.cost =
      fun ω => S.toComplete.cost ω + ∫ t in Ioi (0:ℝ), reserve T C t := by
  funext y
  rw [Complete.cost,integral_congr_ae (price_ae C y),integral_add' (hl.radial y) (payment_bound hT C).1]
  rfl


lemma laws (hl : S.toComplete.Laws) (hT : 0 < T) :
    (augment S T C).toComplete.Laws where
  hp := hl.hp
  continuous := hl.continuous
  momentum := hl.momentum
  decay := hl.decay
  cone x s hs hn := by
    obtain ⟨he,hj⟩ := hl.cone x s hs hn
    have hr := (S.X x).ρ_pos hs.le
    have hδ := div_nonneg (reserve_nonneg T C s) hr.le
    rw [added S T C x hs.le]
    exact ⟨add_nonneg he hδ,hj.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ)
      (mul_nonneg (by norm_num) ((S.X x).hj0 s hs.le)))⟩
  radial x := ((hl.radial x).add (payment_bound hT C).1).congr (price_ae C x).symm
  angular := by
    rw [cost C hl hT]
    exact hl.angular.add (integrable_const _)

lemma energy (hl : S.toComplete.Laws) (hT : 0 < T) :
    2*(augment S T C).toComplete.energy ≤ 2*S.toComplete.energy + C^2/T := by
  have h := (payment_bound hT C).2
  rw [Complete.energy,cost C hl hT,integral_add hl.angular (integrable_const _),integral_const,
    probReal_univ,one_smul,Complete.energy]
  change 2*(((∫ ω, (S.X ω).u ∂skyProb) + _ + (∫ ω, S.toComplete.lower ω ∂skyProb)) / 2) ≤ _
  linarith

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
