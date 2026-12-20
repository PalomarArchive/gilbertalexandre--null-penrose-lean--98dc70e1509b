module

public import NullPenrose.ShearedComplete.RNBeamInt
public import NullPenrose.Restart.Angular
public import NullPenrose.Restart.Fit

/-!
# Matching charged profiles to translated ray moments

Both moment equations are identified in the adapted frame. The magnetic
insertion is paired before angular differentiation, so this calculation
covers zero impact and a vanishing translated strip.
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


variable {θ : Voltage}

namespace Term

lemma dens_integrable (P : Term θ) {a t : ℝ} {p : Arg} (h : Sub θ a (impact p)) (ht : 0 ≤ t) :
    IntervalIntegrable (P.dens a p) MeasureTheory.volume 0 t := by
  have hc : ContinuousOn (P.dens a p) (Icc 0 t) := by
    intro s hs
    exact ((P.smooth_slice h hs.1).continuousAt.comp
      (f := fun s => (p,s)) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  exact hc.intervalIntegrable_of_Icc ht

lemma matched_sum (P Q R : Term θ) {a t : ℝ} {p : Arg} (h : Sub θ a (impact p))
    (h₁ : P.endTime p = t) (h₂ : Q.endTime p = t) (h₃ : R.endTime p = t)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f MeasureTheory.volume 0 (max 0 t))
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (max 0 t))
    (he : ∀ s ∈ Ioo 0 (max 0 t), f s + g s =
      2 * Lker θ a (impact p) * (P.dens a p s + Q.dens a p s + R.dens a p s)) :
    (∫ s in (0:ℝ)..max 0 t, f s) + (∫ s in (0:ℝ)..max 0 t, g s) =
      2 * Lker θ a (impact p) * P.sum Q R a p := by
  have h₀ := le_max_left (0:ℝ) t
  have hi := P.dens_integrable h h₀
  have hj := Q.dens_integrable h h₀
  have hk := R.dens_integrable h h₀
  rw [← intervalIntegral.integral_add hf hg, sum,corr,corr,corr,h₁,h₂,h₃,
    ← intervalIntegral.integral_add hi hj,← intervalIntegral.integral_add (hi.add hj) hk,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_Ioo_of_le h₀ he

end Term

namespace Test

variable (Z : Test θ) (S : Physical) (A : Current) {τ : ℝ} (hτ : 0 ≤ τ) (ω : Angle)

def arg := (sky ω,Z.b (sky ω))

lemma beam_expansion {s : ℝ} (hs : 0 ≤ s) (ht : τ+s < (S.X ω).T) :
    (Z.beam S A hτ ω).M s = (s + shifted S τ (sky ω)) • (1:M2) +
      (S.T (sky ω) - (τ+s)) • adj (block (Z.basis ω) (S.D (τ+s) (sky ω))) := by
  have he := congrArg adj (Z.inner_rep S τ ω ⟨add_nonneg hτ hs,ht.le⟩).matrix
  rw [adj_adj,innerMap,block_add,block_smul,block_smul,basis,block_id,adj_affine] at he
  rw [Z.beam_M S A hτ ω hs,← he,shifted,show τ+s+S.u (sky ω) = s+(S.u (sky ω)+τ) by ring]
  rfl

lemma shift_lt {s : ℝ} (hs : s ∈ Ioo 0 (max 0 (S.T (sky ω) - τ))) :
    τ+s < (S.X ω).T := by
  have he := (lt_max_iff.mp hs.2).resolve_left hs.1.not_gt
  rw [S.graph]
  exact lt_sub_iff_add_lt'.mp he


def xerr (i : Fin 2) (s : ℝ) :=
  (Z.beam S A hτ ω).srcX i s -
    shiftedK θ Z.a (Z.y (sky ω)) (shifted S τ (sky ω)) s * (1:M2) 0 i

def yerr (i : Fin 2) (s : ℝ) :=
  (Z.beam S A hτ ω).srcY i s -
    shiftedY θ Z.a (Z.y (sky ω)) (shifted S τ (sky ω)) s * (1:M2) 1 i

lemma xerr_eq {s : ℝ} (hs : 0 ≤ s) (ht : τ+s < (S.X ω).T) (i : Fin 2) :
    Z.xerr S A hτ ω i s =
      kY θ Z.a (Z.y (sky ω)) s * (S.T (sky ω) - (τ+s)) *
        adj (block (Z.basis ω) (S.D (τ+s) (sky ω))) 0 i := by
  rw [xerr,Beam.srcX,Z.beam_expansion S A hτ ω hs ht,Beam.κ,Z.beam_y]
  simp only [show (Z.beam S A hτ ω).a = Z.a from rfl,
    show (Z.beam S A hτ ω).θ = θ from rfl,shiftedK,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma yerr_eq {s : ℝ} (hs : 0 ≤ s) (ht : τ+s < (S.X ω).T) (i : Fin 2) :
    Z.yerr S A hτ ω i s =
      KY θ Z.a (Z.y (sky ω)) s * (S.T (sky ω) - (τ+s)) *
        adj (block (Z.basis ω) (S.D (τ+s) (sky ω))) 1 i +
      wY θ Z.a (Z.y (sky ω)) s * Z.d ω * (A.star (τ+s,sky ω) ⬝ᵥ Z.basis ω i) := by
  rw [yerr,Beam.srcY,Z.beam_expansion S A hτ ω hs ht,Beam.K,Beam.G,Beam.l,Beam.Ξ,
    Z.beam_t S A hτ ω hs,Current.rotated,ite_eq_left ht,Beam.C,Beam.r,Z.beam_y]
  simp only [show (Z.beam S A hτ ω).a = Z.a from rfl,
    show (Z.beam S A hτ ω).θ = θ from rfl,show (Z.beam S A hτ ω).d = Z.d ω from rfl,
    shiftedY,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,insertRow,Pi.smul_apply,
    project,C₀,wY]
  ring

lemma arg_eq : Z.arg ω = (sky ω,Z.d ω • Z.basis ω 0) :=
  Prod.ext rfl (b_eq_adapted Z.htan _ _)

lemma cross_eq : sky ω ⨯₃ Z.basis ω 0 = Z.basis ω 1 := by
  have h : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  rw [← h.hx,cross_cross_eq_smul_sub_smul,h.hu,dotProduct_comm (Z.basis ω 1),
    h.huv,one_smul,zero_smul,sub_zero]

lemma im_entry (M : Endo) :
    curlVec M ⬝ᵥ sky ω =
      M (Z.basis ω 0) ⬝ᵥ Z.basis ω 1 - M (Z.basis ω 1) ⬝ᵥ Z.basis ω 0 := by
  have h : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  exact h.hx ▸ curlVec_dot_cross M _ _


variable (hcut : τ = 0 ∨ θ.val = 1)

lemma combine {B : Arg → V3} (hB : ContDiff ℝ 2 B)
    (hd : ∀ d p, B (dilate d p) = d • B p) (P : Profile) (s : ℝ) :
    2 * Lker θ Z.a (impact (Z.arg ω)) *
      ((Term.first hcut P).dens Z.a (Z.arg ω) s +
      (Term.second θ τ P).dens Z.a (Z.arg ω) s +
      (A.insert τ θ P B hB hd).dens Z.a (Z.arg ω) s) =
      kY θ Z.a (Z.y (sky ω)) s * P.A (Z.arg ω) (τ+s) +
      hY θ Z.a (Z.y (sky ω)) s * P.B (Z.arg ω) (τ+s) +
      wY θ Z.a (Z.y (sky ω)) s * (A.star (τ+s,sky ω) ⬝ᵥ B (Z.arg ω)) := by
  have hp := (Z.domain ω).L_pos
  simp only [Term.dens,Term.first,Term.second,Current.insert,Current.pairing,
    show impact (Z.arg ω) = Z.y (sky ω) from rfl,show (Z.arg ω).1 = sky ω from rfl,
    isotropic,anisotropic,chargeWeight]
  field_simp

lemma trace_dens {s : ℝ} (hs : s ∈ Ioo 0 (max 0 (S.T (sky ω) - τ))) :
    Z.xerr S A hτ ω 0 s + Z.yerr S A hτ ω 1 s =
      2 * Lker θ Z.a (impact (Z.arg ω)) *
        ((Term.first hcut S.toShape.re).dens Z.a (Z.arg ω) s +
         (Term.second θ τ S.toShape.re).dens Z.a (Z.arg ω) s +
         (A.reInsert τ θ S).dens Z.a (Z.arg ω) s) := by
  have ht := shift_lt S ω hs
  have h : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  rw [Z.xerr_eq S A hτ ω hs.1.le ht,Z.yerr_eq S A hτ ω hs.1.le ht,Current.reInsert]
  erw [Z.combine A ω hcut (B := fun p => p.1 ⨯₃ p.2)
    crossBL.isBoundedBilinearMap.contDiff (by intro d p; simp [dilate]) S.toShape.re s,Z.arg_eq]
  simp only [Shape.re,S.toShape.τ_eq h.hxx,Screen.tr_eq h,map_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,Z.cross_eq,adj,block,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,KY]
  linear_combination -hY θ Z.a (Z.y (sky ω)) s * (S.T (sky ω) - (τ+s)) *
    (S.D (τ+s) (sky ω) (Z.basis ω 0) ⬝ᵥ Z.basis ω 0) * Z.d_sq ω

lemma twist_dens {s : ℝ} (hs : s ∈ Ioo 0 (max 0 (S.T (sky ω) - τ))) :
    Z.yerr S A hτ ω 0 s + -Z.xerr S A hτ ω 1 s =
      2 * Lker θ Z.a (impact (Z.arg ω)) *
        ((Term.first hcut S.toShape.im).dens Z.a (Z.arg ω) s +
         (Term.second θ τ S.toShape.im).dens Z.a (Z.arg ω) s +
         (A.imInsert τ θ S).dens Z.a (Z.arg ω) s) := by
  have ht := shift_lt S ω hs
  have h : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  rw [Z.xerr_eq S A hτ ω hs.1.le ht,Z.yerr_eq S A hτ ω hs.1.le ht,Current.imInsert,
    Z.combine,Z.arg_eq]
  simp only [Shape.im,S.toShape.τ_eq h.hxx,Z.im_entry,map_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,Z.cross_eq,adj,block,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,KY]
  linear_combination hY θ Z.a (Z.y (sky ω)) s * (S.T (sky ω) - (τ+s)) *
    (S.D (τ+s) (sky ω) (Z.basis ω 0) ⬝ᵥ Z.basis ω 1) * Z.d_sq ω


lemma xerr_int (i : Fin 2) :
    IntervalIntegrable (Z.xerr S A hτ ω i) MeasureTheory.volume
      0 (max 0 (S.T (sky ω)-τ)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_left _ _)]
  have h : IntegrableOn (Z.xerr S A hτ ω i) (Ioi 0) :=
    ((Z.beam S A hτ ω).srcX_int i).sub
      (((Z.domain ω).integrableK (shifted S τ (sky ω))).mul_const _)
  exact h.mono_set fun _ hs => hs.1

lemma yerr_int (i : Fin 2) :
    IntervalIntegrable (Z.yerr S A hτ ω i) MeasureTheory.volume
      0 (max 0 (S.T (sky ω)-τ)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_left _ _)]
  have h : IntegrableOn (Z.yerr S A hτ ω i) (Ioi 0) :=
    ((Z.beam S A hτ ω).srcY_int i).sub
      (((Z.domain ω).integrableY (shifted S τ (sky ω))).mul_const _)
  exact h.mono_set fun _ hs => hs.1

lemma trace_sum :
    (∫ s in (0:ℝ)..max 0 (S.T (sky ω)-τ), Z.xerr S A hτ ω 0 s) +
    (∫ s in (0:ℝ)..max 0 (S.T (sky ω)-τ), Z.yerr S A hτ ω 1 s) =
    2 * Lker θ Z.a (Z.y (sky ω)) * reTerm A S hcut Z.a (Z.arg ω) := by
  have he : S.toShape.τ (sky ω) - τ = S.T (sky ω) - τ :=
    congrArg (· - τ) (S.toShape.τ_eq (nVec_dot_self _ _))
  exact Term.matched_sum (Term.first hcut S.toShape.re) (Term.second θ τ S.toShape.re)
    (A.reInsert τ θ S) (p := Z.arg ω) (a := Z.a) (Z.domain ω) he he he
    (Z.xerr_int S A hτ ω 0) (Z.yerr_int S A hτ ω 1)
    (fun _ hs => Z.trace_dens S A hτ ω hcut hs)

lemma twist_sum :
    (∫ s in (0:ℝ)..max 0 (S.T (sky ω)-τ), Z.yerr S A hτ ω 0 s) -
    (∫ s in (0:ℝ)..max 0 (S.T (sky ω)-τ), Z.xerr S A hτ ω 1 s) =
    2 * Lker θ Z.a (Z.y (sky ω)) * imTerm A S hcut Z.a (Z.arg ω) := by
  have he : S.toShape.τ (sky ω) - τ = S.T (sky ω) - τ :=
    congrArg (· - τ) (S.toShape.τ_eq (nVec_dot_self _ _))
  rw [sub_eq_add_neg,← intervalIntegral.integral_neg]
  exact Term.matched_sum (Term.first hcut S.toShape.im) (Term.second θ τ S.toShape.im)
    (A.imInsert τ θ S) (p := Z.arg ω) (a := Z.a) (Z.domain ω) he he he
    (Z.yerr_int S A hτ ω 0) (Z.xerr_int S A hτ ω 1).neg
    (fun _ hs => Z.twist_dens S A hτ ω hcut hs)


lemma Tm_re :
    (plus (Z.beam S A hτ ω).Tm).re =
    1 + Lker θ Z.a (Z.y (sky ω)) *
      (shifted S τ (sky ω) - c θ Z.a (Z.y (sky ω)) + reTerm A S hcut Z.a (Z.arg ω)) := by
  have ht := Z.trace_sum S A hτ ω hcut
  unfold xerr yerr at ht
  change ((Z.beam S A hτ ω).TX 0 + (Z.beam S A hτ ω).TY 1) / 2 = _
  rw [Z.TX_eq,Z.TY_eq,Matrix.one_apply_eq,Matrix.one_apply_eq,mul_one,mul_one,baseY]
  simp only [Matrix.one_apply_eq] at ht
  linarith

lemma Tm_im :
    (plus (Z.beam S A hτ ω).Tm).im =
    Lker θ Z.a (Z.y (sky ω)) * imTerm A S hcut Z.a (Z.arg ω) := by
  have ht := Z.twist_sum S A hτ ω hcut
  unfold xerr yerr at ht
  change ((Z.beam S A hτ ω).TY 0 - (Z.beam S A hτ ω).TX 1) / 2 = _
  rw [Z.TY_eq,Z.TX_eq,Matrix.one_apply_ne one_ne_zero,Matrix.one_apply_ne zero_ne_one,
    mul_zero,mul_zero,zero_add,zero_add]
  simp only [Matrix.one_apply_ne one_ne_zero,Matrix.one_apply_ne zero_ne_one] at ht
  linarith

theorem beam_moment :
    (Z.beam S A hτ ω).ζ.re = Lker θ Z.a (Z.y (sky ω)) *
      (divS Z.b ω.1 ω.2 / 2 + shifted S τ (sky ω) - c θ Z.a (Z.y (sky ω)) +
        reTerm A S hcut Z.a (Z.arg ω)) ∧
    (Z.beam S A hτ ω).ζ.im = Lker θ Z.a (Z.y (sky ω)) *
      (curlS Z.b ω.1 ω.2 / 2 + imTerm A S hcut Z.a (Z.arg ω)) := by
  have hz : (Z.beam S A hτ ω).ζ =
      (Lker θ Z.a (Z.y (sky ω)) : ℂ) * plus (Hadapt Z.b ω.1 ω.2) +
       plus (Z.beam S A hτ ω).Tm - 1 := by
    rw [Beam.ζ,Beam.moment,plus_sub,plus_add,plus_smul,plus_one,Z.beam_L]
    rfl
  rw [hz, plus_Hadapt, plus_Hframe]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.one_im,Z.Tm_re S A hτ ω hcut,Z.Tm_im S A hτ ω hcut]
  constructor <;> ring

end Test

/-- Both charged moment equations are solvable at the original cut and
at every extremal restart, with the actual tangential current and coframe. -/
theorem fit (S : Physical) (A : Current) {τ : ℝ} (hτ : 0 ≤ τ)
    (hcut : τ = 0 ∨ θ.val = 1) :
    ∃ (Z : Test θ) (ζ : ℂ), Fitted S A hτ Z ζ := by
  have hu := shift_smooth S τ
  have hp := shift_pos S hτ
  obtain ⟨m, hm, F, G, hF, hG⟩ := terms A S hcut (mean_pos hu.continuous hp)
  have hs := exists_solution hu hp hm F G
  rw [hF,hG] at hs
  obtain ⟨W⟩ := hs
  refine ⟨W.toTest,W.ζ,W.fit,fun ω => ?_⟩
  obtain ⟨hr,hi⟩ := W.toTest.beam_moment S A hτ ω hcut
  exact Complex.ext (hr.trans (W.divergence ω)) (hi.trans (W.curl ω))

end RN


end

end NullPenrose.ShearedFit
