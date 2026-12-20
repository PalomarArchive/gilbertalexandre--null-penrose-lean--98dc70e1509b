module

public import NullPenrose.Restart.FitMap

/-!
# The coupled Hodge solution and the charged Bochner bound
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


open NullPenrose.Theorem12Fit (dot_ofLp)
open NullPenrose.Fit.FitData NullPenrose.SphereGreenOperator

namespace RN

variable {θ : Voltage} {u : V3 → ℝ} {M : ℝ}

namespace Window

variable (W : Window θ u) (F G : Kernel θ (mean u) M) (z : State)

def correction (p : Arg) := W.shift F z * W.cap.inverse (W.a z) p - F.capped W.cap (W.a z) p

def divSource (p : Arg) :=
  2 * (W.cap.intercept (W.a z) p - u p.1 - (avg (W.time z) - mean u) + W.correction F z p)

def curlSource (p : Arg) := 2 * W.correction F z p

theorem correction_smooth : ContDiff ℝ 2 (W.correction F z) :=
  (contDiff_const.mul (W.cap.inverse_smooth (W.pos z))).sub
    (F.capped_smooth W.cap (W.pos z))

theorem div_smooth : ContDiff ℝ 2 (W.divSource F z) :=
  contDiff_const.mul ((((W.cap.intercept_smooth (W.pos z)).sub
    (W.smooth.comp contDiff_fst)).sub contDiff_const).add (W.correction_smooth F z))

theorem curl_smooth : ContDiff ℝ 2 (W.curlSource F z) :=
  contDiff_const.mul (W.correction_smooth F z)

theorem correction_eq (x : Sph) :
    W.correction F z (arg z x) = W.balance F z x := rfl

theorem div_eq (x : Sph) :
    W.divSource F z (arg z x) = (W.sources F G z).1 x := rfl

theorem curl_eq (x : Sph) :
    W.curlSource G z (arg z x) = (W.sources F G z).2 x := rfl

/-- A continuous fixed point has a C² tangent representative satisfying
the local angular equations everywhere on the sky. -/
theorem field (hz : W.update F G z = z) :
    ∃ B : V3 → V3, ContDiff ℝ 2 B ∧ (∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0) ∧
      (∀ x : Sph, B (pt x) = WithLp.ofLp (z.2 x)) ∧
      (∀ x ∈ S2, divA B x = W.divSource F z (x, B x)) ∧
      ∀ x ∈ S2, curlA B x = W.curlSource G z (x, B x) := by
  let f := (W.sources F G z).1
  let g := (W.sources F G z).2
  have he : z.2 = hodgeOp (f,g) := (congrArg Prod.snd hz).symm
  have hc (ψ : Arg → ℝ) (hs : ContDiff ℝ 2 ψ)
      {h : SF} (hh : ∀ x : Sph, ψ (arg z x) = h x) :
      Composed f g h := by
    refine composed_of_hodge (Ψ := fun p => ψ (WithLp.ofLp p.1, WithLp.ofLp p.2))
      (hs.comp ((PiLp.contDiff_ofLp.comp contDiff_fst).prodMk
        (PiLp.contDiff_ofLp.comp contDiff_snd))) ?_
    intro y
    rw [← hh, arg, he]
  obtain ⟨B,hB,ht,hb,hF,hG⟩ := hodge_bootstrap
    (hc _ (W.div_smooth F z) (W.div_eq F G z)) (hc _ (W.curl_smooth G z) (W.curl_eq F G z))
  have hb' (x : Sph) : B (pt x) = WithLp.ofLp (z.2 x) := by rw [he,← hb]
  have hm := W.sources_mean F G z
  refine ⟨B,hB,ht,hb',?_,?_⟩
  · intro x hx
    obtain ⟨t,p,rfl⟩ := exists_nVec_eq hx
    rw [← divS_eq_divA,hF,hm.1,sub_zero,← W.div_eq F G z,arg,← hb']
    rfl
  · intro x hx
    obtain ⟨t,p,rfl⟩ := exists_nVec_eq hx
    rw [← curlS_eq_curlA,hG,hm.2,sub_zero,← W.curl_eq F G z,arg,← hb']
    rfl

theorem correction_bound (p q : Arg) (hp : p.1 ∈ S2)
    (ho : p.2 ⬝ᵥ q.2 = 0) (hq : ‖q.1‖ ≤ 1) (hq' : ‖q.2‖ ≤ Real.sqrt (impact p)) :
    |fderiv ℝ (W.correction F z) p q| ≤ M := by
  have hi := (W.cap.inverse_smooth (W.pos z)).differentiable (by norm_num) p
  have hf := (F.capped_smooth W.cap (W.pos z)).differentiable (by norm_num) p
  unfold correction
  rw [fderiv_fun_sub (hi.const_mul _) hf, fderiv_const_mul hi,
    sub_apply, smul_apply, W.cap.inverse_orth (W.pos z) ho, smul_zero, zero_sub, abs_neg]
  exact F.capped_angular W.cap (W.pos z) (W.lower z) p hp q ho hq hq'

theorem curl_bound (p q : Arg) (hp : p.1 ∈ S2)
    (ho : p.2 ⬝ᵥ q.2 = 0) (hq : ‖q.1‖ ≤ 1) (hq' : ‖q.2‖ ≤ Real.sqrt (impact p)) :
    |fderiv ℝ (W.curlSource F z) p q| ≤ 2*M := by
  unfold curlSource
  rw [fderiv_const_mul ((W.correction_smooth F z).differentiable (by norm_num) p),
    smul_apply, smul_eq_mul, abs_mul, abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left (W.correction_bound F z p q hp ho hq hq') two_pos.le

theorem div_bound {N : ℝ} (hdu : ∀ x ∈ S2, ‖fderiv ℝ u x‖ ≤ N)
    (p q : Arg) (hp : p.1 ∈ S2)
    (ho : p.2 ⬝ᵥ q.2 = 0) (hq : ‖q.1‖ ≤ 1) (hq' : ‖q.2‖ ≤ Real.sqrt (impact p)) :
    |fderiv ℝ (W.divSource F z) p q| ≤ 2*(N+M) := by
  have h₁ := (W.cap.intercept_smooth (W.pos z)).differentiable (by norm_num) p
  have hu := W.smooth.differentiable (by norm_num) p.1
  have h₂ := hu.comp p differentiableAt_fst
  have h₃ := (W.correction_smooth F z).differentiable (by norm_num) p
  have he : |fderiv ℝ u p.1 q.1| ≤ N := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ u p.1).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hq).trans (hdu _ hp))
  have hd := ((h₁.fun_sub h₂).sub_const (avg (W.time z) - mean u)).fun_add h₃
  have hh := W.correction_bound F z p q hp ho hq hq'
  change |fderiv ℝ (fun r => 2 *
    (W.cap.intercept (W.a z) r - (u ∘ Prod.fst) r - (avg (W.time z)-mean u)
      + W.correction F z r)) p q| ≤ _
  rw [fderiv_const_mul hd,smul_apply,smul_eq_mul,abs_mul,abs_of_pos two_pos]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  rw [fderiv_fun_add ((h₁.fun_sub h₂).sub_const _) h₃, fderiv_sub_const,
    fderiv_fun_sub h₁ h₂, add_apply,sub_apply,W.cap.intercept_orth (W.pos z) ho,zero_sub,
    fderiv_comp _ hu differentiableAt_fst, fderiv_fst]
  exact (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact he) hh)

theorem bochner_bound {N : ℝ} (hdu : ∀ x ∈ S2, ‖fderiv ℝ u x‖ ≤ N)
    (x : V3) (hx : x ∈ S2) (e₁ e₂ : V3) (E : Frame e₁ e₂ x) (d : ℝ) (hd : 0 ≤ d) :
    |fderiv ℝ (W.divSource F z) (x, d • e₁) (e₁, -d • x)| +
      |fderiv ℝ (W.curlSource G z) (x, d • e₁) (e₂, 0)| +
      |fderiv ℝ (W.divSource F z) (x, d • e₁) (0, d • e₂)| +
      |fderiv ℝ (W.curlSource G z) (x, d • e₁) (0, d • e₂)| ≤ 4*N+8*M := by
  have ho1 : (d • e₁) ⬝ᵥ (-d • x) = 0 := by
    rw [smul_dotProduct, dotProduct_smul, E.hux]; simp
  have ho2 : (d • e₁) ⬝ᵥ (d • e₂) = 0 := by
    rw [smul_dotProduct, dotProduct_smul, E.huv]; simp
  have hn : Real.sqrt ((d • e₁) ⬝ᵥ (d • e₁)) = d := by
    rw [smul_dotProduct, dotProduct_smul, E.hu, smul_eq_mul, smul_eq_mul, mul_one,
      Real.sqrt_mul_self hd]
  have h1 : ‖-d • x‖ ≤ Real.sqrt ((d • e₁) ⬝ᵥ (d • e₁)) := by
    rw [hn, norm_smul, norm_neg, Real.norm_of_nonneg hd]
    exact mul_le_of_le_one_right hd (norm_le_one_of_dot hx)
  have h2 : ‖d • e₂‖ ≤ Real.sqrt ((d • e₁) ⬝ᵥ (d • e₁)) := by
    rw [hn, norm_smul, Real.norm_of_nonneg hd]
    exact mul_le_of_le_one_right hd (norm_le_one_of_dot E.hv)
  have h0 : ‖(0 : V3)‖ ≤ 1 := by simp
  have h₁ := W.div_bound F z hdu (x, d • e₁) (e₁, -d • x) hx ho1
    (norm_le_one_of_dot E.hu) h1
  have h₂ := W.curl_bound G z (x, d • e₁) (e₂, 0) hx (by simp) (norm_le_one_of_dot E.hv)
    (by simp)
  have h₃ := W.div_bound F z hdu (x, d • e₁) (0, d • e₂) hx ho2 h0 h2
  have h₄ := W.curl_bound G z (x, d • e₁) (0, d • e₂) hx ho2 h0 h2
  linarith

/-- Uniform control of the impact and the divergence source at a largest
impact. This estimate is independent of both cutoffs. -/
theorem maximum {N : ℝ} (hdu : ∀ x ∈ S2, ‖fderiv ℝ u x‖ ≤ N)
    (hz : W.update F G z = z) :
    ∃ x : Sph, (∀ y : Sph, impact (arg z y) ≤ impact (arg z x)) ∧
      Real.sqrt (impact (arg z x)) ≤ 3 * (4*N+8*M) ∧
      |(W.sources F G z).1 x| ≤ 3 * (4*N+8*M) := by
  obtain ⟨B,hB,ht,hb,hD,hC⟩ := W.field F G z hz
  obtain ⟨n,hn,hmax,_,_,_,_,hBM⟩ :=
    SharpnessAndBochner.exists_bochnerMax_of_fixed_point hB ht
      (fun _ => (W.div_smooth F z).differentiable (by norm_num) _)
      (fun _ => (W.curl_smooth G z).differentiable (by norm_num) _) hD hC
      (W.bochner_bound F G z hdu)
  let x : Sph := ⟨WithLp.toLp 2 n, mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one hn)⟩
  have hx : pt x = n := rfl
  have he (y : Sph) : impact (arg z y) = B (pt y) ⬝ᵥ B (pt y) := by rw [hb]; rfl
  refine ⟨x,fun y => ?_,?_,?_⟩
  · rw [he,he,hx]
    exact hmax _ (ofLp_dot_self y)
  · rw [he,hx]
    exact BochnerFit.bochner_d_le hBM
  · have hd : (W.sources F G z).1 x = divA B n := by
      rw [hD n hn,← W.div_eq F G z,← hx,hb]
      rfl
    rw [hd]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (BochnerFit.bochner_FC_le hBM)

end Window

end RN


end

end NullPenrose.ShearedFit
