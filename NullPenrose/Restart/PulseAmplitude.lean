module

public import NullPenrose.ShearedComplete.RNModels
public import NullPenrose.Characteristic.ZonalCaps
public import NullPenrose.ChargedPenrose
public import NullPenrose.ShearedComplete.ScreenMetric

/-!
# A smooth meridional amplitude for a radiative focusing pulse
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

/-!
At the initial cut use the angular radius b − d(1−x^(2N)), where x is
the height. Increasing N makes the two exceptional caps arbitrarily
small. The amplitude one-form realizing this deficit is globally smooth,
including at both poles.
-/

def initialRadius (b d : ℝ) (N : ℕ) (x : ℝ) := b - d * (1 - x^(2*N))

def meanSq (b d : ℝ) (N : ℕ) :=
  (b-d)^2 + 2*(b-d)*d/(2*(N:ℝ)+1) + d^2/(4*(N:ℝ)+1)

theorem even_moment (M : ℕ) :
    (∫ η : Angle, Real.cos η.1 ^ (2*M) ∂skyProb) = 1 / (2*(M:ℝ)+1) := by
  rw [ZonalCaps.zonal_mean_north (F := fun t => t^(2*M)) (by fun_prop),integral_pow]
  rw [pow_succ (-1:ℝ),pow_mul (-1:ℝ)]
  norm_num
  ring

theorem sky_mean (b d : ℝ) (N : ℕ) :
    (∫ η : Angle, initialRadius b d N ((sky η) 2)^2 ∂skyProb) = meanSq b d N := by
  let f := fun M : ℕ => fun η : Angle => Real.cos η.1 ^ (2*M)
  have hf (M : ℕ) : Integrable (f M) skyProb :=
    integrable_skyProb (Continuous.continuousOn (by unfold f; fun_prop))
  have hh : (fun η : Angle => initialRadius b d N ((sky η) 2)^2) =
      fun η => (b-d)^2 + 2*(b-d)*d * f N η + d^2 * f (2*N) η := by
    funext η
    have he : Real.cos η.1 ^ (2*(2*N)) = (Real.cos η.1 ^ (2*N)) ^ 2 := by
      rw [mul_comm 2 (2*N),pow_mul]
    simp [f,initialRadius,sky,nVec,he]
    ring
  have he (M : ℕ) : (∫ η, f M η ∂skyProb) = 1 / (2*(M:ℝ)+1) := even_moment M
  have hi : Integrable (fun η => (b-d)^2 + 2*(b-d)*d * f N η) skyProb :=
    (integrable_const _).add ((hf N).const_mul _)
  rw [hh,integral_add hi ((hf (2*N)).const_mul _),
    integral_add (integrable_const _) ((hf _).const_mul _),integral_const_mul,integral_const_mul,
    he,he,integral_const,probReal_univ,one_smul,meanSq]
  push_cast
  ring


structure Amplitude where
  a : ℝ
  b : ℝ
  N : ℕ
  d : ℝ
  ha : 0 < a
  hab : a < b
  hN : 0 < N
  hd : 0 < d
  hdb : d < b
  mean : meanSq b d N = a^2

theorem amplitude_exists {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃ C : Amplitude, C.a = a ∧ C.b = b := by
  have h := ha.trans hb
  obtain ⟨M,hM⟩ := exists_nat_gt (b^2 / a^2)
  have hN : 0 < M := by exact_mod_cast (div_pos (sq_pos_of_pos h) (sq_pos_of_pos ha)).trans hM
  have he : meanSq b b M < a^2 := by
    have hm : 0 < (M:ℝ) := by positivity
    have ht := (div_lt_iff₀ (sq_pos_of_pos ha)).mp hM
    simp only [meanSq,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_div,zero_add]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [ht,mul_pos hm (sq_pos_of_pos ha),sq_pos_of_pos ha]
  have hf : a^2 < meanSq b 0 M := by simp [meanSq]; nlinarith
  have hc : Continuous (fun d => meanSq b d M) := by unfold meanSq; fun_prop
  obtain ⟨d,hd,heq⟩ := intermediate_value_Icc' h.le hc.continuousOn ⟨he.le,hf.le⟩
  have hz : 0 < d := hd.1.lt_of_ne fun eq => hf.ne (eq ▸ heq).symm
  have hp : d < b := hd.2.lt_of_ne fun eq => he.ne (eq ▸ heq)
  exact ⟨⟨a,b,M,d,ha,hb,hN,hz,hp,heq⟩,rfl,rfl⟩


namespace Amplitude

variable (C : Amplitude)

def raw (x : ℝ) := C.d * (1 - x^(2*C.N))

def weight (x : ℝ) := C.raw x * Real.smoothTransition (1 + C.raw x / C.d)

def coefficient (x : ℝ) :=
  Real.sqrt (C.d * ∑ j ∈ Finset.range C.N, (x^2)^j)

def axis : V3 := ![0,0,1]

def meridian (u : V3) := C.coefficient (u 2) • tproj u axis

theorem raw_smooth : ContDiff ℝ ∞ C.raw := by unfold raw; fun_prop

theorem weight_smooth : ContDiff ℝ ∞ C.weight :=
  C.raw_smooth.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.add (C.raw_smooth.div_const _)))

theorem coefficient_sq_pos (x : ℝ) :
    0 < C.d * ∑ j ∈ Finset.range C.N, (x^2)^j :=
  mul_pos C.hd (Finset.sum_pos'
    (fun _ _ => pow_nonneg (sq_nonneg _) _)
    ⟨0,Finset.mem_range.mpr C.hN,by simp⟩)

theorem coefficient_smooth : ContDiff ℝ ∞ C.coefficient := by
  unfold coefficient
  exact ContDiff.sqrt (by fun_prop) fun x => (C.coefficient_sq_pos x).ne'

theorem meridian_smooth : ContDiff ℝ ∞ C.meridian :=
  (C.coefficient_smooth.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)).smul
    (contDiff_tproj contDiff_id contDiff_const)

theorem weight_bounds (x : ℝ) : -C.d ≤ C.weight x ∧ C.weight x ≤ C.d := by
  have hx : C.raw x ≤ C.d :=
    mul_le_of_le_one_right C.hd.le (sub_le_self _ (by rw [pow_mul]; positivity))
  have hl := Real.smoothTransition.nonneg (1+C.raw x/C.d)
  have hu := Real.smoothTransition.le_one (1+C.raw x/C.d)
  rw [weight]
  by_cases h : C.raw x ≤ -C.d
  · have hh : 1 + C.raw x / C.d ≤ 0 := by
      rw [← le_neg_iff_add_nonpos_left,div_le_iff₀ C.hd]
      simpa using h
    rw [Real.smoothTransition.zero_of_nonpos hh,mul_zero]
    exact ⟨neg_nonpos.mpr C.hd.le,C.hd.le⟩
  exact ⟨by nlinarith [C.hd],by nlinarith [C.hd]⟩


theorem meridian_tangent {u : V3} (hu : u ∈ S2) : C.meridian u ⬝ᵥ u = 0 := by
  rw [meridian,smul_dotProduct,tproj_tangent hu,smul_zero]

theorem meridian_sq {u : V3} (hu : u ∈ S2) :
    C.meridian u ⬝ᵥ C.meridian u = C.raw (u 2) := by
  have hx : axis ⬝ᵥ u = u 2 := by simp [axis,dotProduct,Fin.sum_univ_three]
  have hv : axis ⬝ᵥ axis = 1 := by simp [axis,dotProduct,Fin.sum_univ_three]
  have he : tproj u axis ⬝ᵥ tproj u axis = 1 - (u 2)^2 := by
    rw [tproj,hx,sub_dotProduct,dotProduct_sub,dotProduct_smul,hv,hx,smul_dotProduct,
      dotProduct_sub,dotProduct_smul,dotProduct_comm u axis,hx,show u ⬝ᵥ u = 1 from hu]
    simp [pow_two]
  rw [meridian,smul_dotProduct,dotProduct_smul,he,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← pow_two,coefficient,Real.sq_sqrt (C.coefficient_sq_pos _).le,raw,pow_mul]
  linear_combination -C.d * geom_sum_mul ((u 2)^2) C.N

theorem weight_eq {u : V3} (hu : u ∈ S2) : C.weight (u 2) = C.raw (u 2) := by
  have hp : 0 ≤ C.raw (u 2) := by
    rw [← C.meridian_sq hu,dotProduct]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [weight,Real.smoothTransition.one_of_one_le
    (le_add_of_nonneg_right (div_nonneg hp C.hd.le)),mul_one]

theorem norm_identity {u : V3} (hu : u ∈ S2) :
    C.meridian u ⬝ᵥ C.meridian u = C.weight (u 2) := by
  rw [C.meridian_sq hu,C.weight_eq hu]

theorem horizon :
    (∫ η : Angle, (C.b - C.weight ((sky η) 2))^2 ∂skyProb) = C.a^2 := by
  have hh (η : Angle) : C.weight ((sky η) 2) = C.raw ((sky η) 2) :=
    C.weight_eq (nVec_dot_self _ _)
  simp_rw [hh]
  exact (sky_mean C.b C.d C.N).trans C.mean

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
