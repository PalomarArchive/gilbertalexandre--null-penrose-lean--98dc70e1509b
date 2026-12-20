module

public import NullPenrose.ShearedComplete.D3Terms
public import NullPenrose.ShearedComplete.RadiationScale

/-!
# Uniform angular estimates up to the critical comparison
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


namespace InfiniteTerm

variable {θ : Voltage} (P : InfiniteTerm θ) {a s C : ℝ} {p q : Arg}

lemma point_bound (h : Sub θ a (impact p)) (hx : p.1 ∈ S2)
    (ho : p.2 ⬝ᵥ q.2 = 0) (hq : ‖q.1‖ ≤ 1) (hv : ‖q.2‖ ≤ Real.sqrt (impact p))
    (hs : 0 ≤ s) (hA : ∀ r, ‖r‖ ≤ 1 → JetBound (P.A s) r C) :
    |P.dens a p s| ≤ (|P.W a (impact p) s| * (Real.sqrt (impact p))^P.n) * C ∧
    |Tail.angular (P.dens a) p s q| ≤
      (|P.W a (impact p) s| * (Real.sqrt (impact p))^P.n) * C := by
  let d := Real.sqrt (impact p)
  obtain ⟨r,t,hr,ht,hrp,htq⟩ := unit_dilate hx hq hv
  have hf : ContDiff ℝ 2 (fun z : Arg × ℝ => P.A z.2 z.1) :=
    P.hA.smooth.comp (contDiff_snd.prodMk contDiff_fst)
  have he := dilate_deriv (A := fun q z => P.A z q) hf (P.degree d) r t s
  have hd := P.degree d r s
  change dilate d r = p at hrp
  change dilate d t = q at htq
  rw [hrp,htq] at he
  rw [hrp] at hd
  have hh : 0 ≤ d := Real.sqrt_nonneg _
  have hh' (z : ℝ) (hz : ‖z‖ ≤ C) : |P.W a (impact p) s * (d^P.n*z)| ≤
      (|P.W a (impact p) s| * (Real.sqrt (impact p))^P.n) * C := by
    rw [Real.norm_eq_abs] at hz
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hh _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (mul_nonneg (abs_nonneg _) (pow_nonneg hh _))
  rw [P.diff_dens h hs ho,dens,hd,he]
  exact ⟨hh' _ (hA r hr).val,hh' _ ((hA r hr).apply ht)⟩


lemma normalized_bound {y m : ℝ} {F k : ℝ → ℝ} (hc : 0 ≤ C)
    (hi : IntegrableOn k (Ioi 0)) (he : (∫ s in Ioi (0:ℝ), k s) ≤ m)
    (hk : ∀ s, 0 ≤ s → |P.W a y s| * (Real.sqrt y)^P.n ≤ k s)
    (hf : ∀ s, 0 < s → |F s| ≤ (|P.W a y s| * (Real.sqrt y)^P.n) * C) :
    |∫ t in Ioi (0:ℝ), F t| ≤ m*C := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (Integrable.mul_const hi C) ?_).trans ?_
  swap
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right he hc
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
    (Real.norm_eq_abs _).trans_le ((hf _ ht).trans (mul_le_mul_of_nonneg_right (hk _ ht.le) hc))

lemma kernel (l : ℝ) : ∃ m : ℝ, 0 ≤ m ∧ ∃ K : Kernel θ l m, K.Q = P.corr := by
  obtain ⟨C,hc,hC⟩ := P.hA.bound _ (isCompact_closedBall (0:Arg) 1)
  have hm (s : ℝ) (hs : 0 ≤ s) (r : Arg) (hr : ‖r‖ ≤ 1) : JetBound (P.A s) r C :=
    hC s hs r (by rwa [Metric.mem_closedBall,dist_zero_right])
  obtain ⟨m,h₀,hb⟩ := P.bounded
  have h₁ := zero_le_one.trans hc
  refine ⟨m*C,mul_nonneg h₀ h₁,⟨P.corr,fun _ _ h => P.continuous_corr h,
    fun _ _ h => P.smooth_corr h,?_,?_⟩,rfl⟩
  · intro a p _ h hx
    obtain ⟨k,hi,he,hk⟩ := hb h
    exact normalized_bound P (F := P.dens a p) h₁ hi he hk fun s hs =>
      (P.point_bound h hx (q := 0) (by simp) (by simp) (by simp) hs.le (hm _ hs.le)).1
  intro a p _ h hx q ho hq hv
  rw [P.derivative h q]
  obtain ⟨k,hi,he,hk⟩ := hb h
  exact normalized_bound P h₁ hi he hk fun s hs =>
    (P.point_bound h hx ho hq hv hs.le (hm _ hs.le)).2


def first (A : ℝ → Arg → ℝ) (hA : Controlled A)
    (h : ∀ d p s, A s (dilate d p) = A s p)
    (θ : Voltage := uncharged) : InfiniteTerm θ where
  A := A
  W := isotropic θ
  G := Compact.first θ
  n := 0
  hA := hA
  hW h hs := h.normalize (F := kY θ) (h.smooth_kY hs)
  hG _ ht := Compact.smooth_first ht
  degree d p s := by rw [pow_zero,one_mul,h]
  compact h hs := h.reciprocal_iso hs
  bounded := by
    refine ⟨1,zero_le_one,fun {_ _} h =>
      ⟨_,h.iso_integral.1,h.iso_integral.2,fun s hs => ?_⟩⟩
    have hp := mul_pos two_pos h.L_pos
    rw [pow_zero,mul_one,isotropic,kY,abs_of_nonneg (div_nonneg
      (k_nonneg θ h.ha (h.ge hs)) hp.le)]

def second (A : ℝ → Arg → ℝ) (hA : Controlled A)
    (h : ∀ d p s, A s (dilate d p) = d^2 * A s p)
    (θ : Voltage := uncharged) : InfiniteTerm θ where
  A := A
  W := anisotropic θ
  G := Compact.second θ
  n := 2
  hA := hA
  hW h hs := h.normalize (F := hY θ) (h.smooth_hY hs)
  hG _ ht := Compact.smooth_second ht
  degree := h
  compact h hs := h.reciprocal_aniso hs
  bounded := by
    refine ⟨112,by norm_num,fun {_ _} h => ⟨_,(h.inverse_integral 112).1,
      (h.inverse_integral 112).2.le,fun _ hs => h.aniso_uniform hs⟩⟩

end InfiniteTerm

end RN


end

end NullPenrose.ShearedFit
