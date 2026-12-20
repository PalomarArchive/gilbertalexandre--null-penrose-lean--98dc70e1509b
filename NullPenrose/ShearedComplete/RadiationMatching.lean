module

public import NullPenrose.ShearedComplete.RadiationTerm
public import NullPenrose.ShearedComplete.RadiationBeam
public import NullPenrose.ShearedComplete.D3Matching

/-!
# Matching both charged moments on a complete smooth end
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

variable (A : Radiation) (S : D3Smooth) (h : A.Regular) {θ : Voltage}
  (Z : Test θ) (ω : Angle) {s : ℝ}

lemma beam_expansion (hs : 0 ≤ s) :
    (A.beam S.toComplete h Z ω).M s = (s+S.u (sky ω)) • (1:M2) +
      adj (block (Z.basis ω) (S.B.D (s,sky ω))) := by
  have hr : Represents (Z.basis ω) (sky ω) (S.B.C S.u s (sky ω))
      ((A.beam S.toComplete h Z ω).M s) := by
    rw [A.beam_M]
    exact Turn.represents (Z.angle ω) (S.realize ω s hs)
  have he := congrArg adj hr.matrix
  rw [adj_adj,Residual.C,block_add,block_smul,Test.basis,block_id] at he
  rw [← he]
  simpa only [Test.basis,one_smul] using adj_affine (s+S.u (sky ω)) 1
    (block (Z.basis ω) (S.B.D (s,sky ω)))

lemma inserted (s : ℝ) (i : Fin 2) :
    let N := A.beam S.toComplete h Z ω
    N.G s * N.l s * N.Ξ s i =
      wY θ Z.a (Z.y (sky ω)) s * Z.d ω * (A.star (s,sky ω) ⬝ᵥ Z.basis ω i) := by
  dsimp only
  rw [Beam.G,Beam.l,Beam.Ξ,Beam.C,Beam.r,A.beam_y,A.beam_t]
  simp only [show (A.beam S.toComplete h Z ω).a = Z.a from rfl,
    show (A.beam S.toComplete h Z ω).θ = θ from rfl,
    show (A.beam S.toComplete h Z ω).d = Z.d ω from rfl,
    rotated,insertRow,Pi.smul_apply,smul_eq_mul,project,C₀,wY]
  ring

lemma trace_dens (hs : 0 ≤ s) :
    (A.beam S.toComplete h Z ω).srcX 0 s + (A.beam S.toComplete h Z ω).srcY 1 s =
      (kY θ Z.a (Z.y (sky ω)) s + KY θ Z.a (Z.y (sky ω)) s) * (s + S.u (sky ω)) +
      A.adjustment θ S.B re Z.a (Z.arg ω) s := by
  have hF : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  rw [Beam.srcX,Beam.srcY,A.inserted S h Z ω,A.beam_expansion S h Z ω hs,
    Beam.κ,Beam.K,A.beam_y,adjustment]
  rw [show impact (Z.arg ω) = Z.y (sky ω) from rfl,Z.arg_eq]
  dsimp only
  generalize S.B.D (s,sky ω) = M
  simp only [show (A.beam S.toComplete h Z ω).θ = θ from rfl,
    show (A.beam S.toComplete h Z ω).a = Z.a from rfl,re,smul_eq_mul,
    Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,
    Probe.trace,LinearMap.coe_mk,AddHom.coe_mk,Screen.tr_eq hF,map_smul,
    smul_dotProduct,dotProduct_smul,adj,block,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,KY,Z.cross_eq]
  linear_combination -hY θ Z.a (Z.y (sky ω)) s *
    (M (Z.basis ω 0) ⬝ᵥ Z.basis ω 0) * Z.d_sq ω

lemma twist_dens (hs : 0 ≤ s) :
    (A.beam S.toComplete h Z ω).srcY 0 s - (A.beam S.toComplete h Z ω).srcX 1 s =
      A.adjustment θ S.B im Z.a (Z.arg ω) s := by
  rw [Beam.srcX,Beam.srcY,A.inserted S h Z ω,A.beam_expansion S h Z ω hs,
    Beam.κ,Beam.K,A.beam_y,adjustment]
  rw [show impact (Z.arg ω) = Z.y (sky ω) from rfl,Z.arg_eq]
  dsimp only
  generalize S.B.D (s,sky ω) = M
  simp only [show (A.beam S.toComplete h Z ω).θ = θ from rfl,
    show (A.beam S.toComplete h Z ω).a = Z.a from rfl,im,smul_eq_mul,mul_zero,
    Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne one_ne_zero,Matrix.one_apply_ne zero_ne_one,
    Probe.twist,LinearMap.coe_mk,AddHom.coe_mk,Z.im_entry,Z.cross_eq,map_smul,
    smul_dotProduct,dotProduct_smul,adj,block,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,KY]
  linear_combination hY θ Z.a (Z.y (sky ω)) s *
    (M (Z.basis ω 0) ⬝ᵥ Z.basis ω 1) * Z.d_sq ω




lemma Tm_re : (plus (A.beam S.toComplete h Z ω).Tm).re =
    1 + Lker θ Z.a (Z.y (sky ω)) * (S.u (sky ω) - c θ Z.a (Z.y (sky ω))
      + A.sum h θ S.B re Z.a (Z.arg ω)) := by
  let N := A.beam S.toComplete h Z ω
  obtain ⟨hm,he⟩ := shift_int (p := Z.arg ω) (θ := θ) (a := Z.a) (Z.domain ω) (S.u (sky ω))
  obtain ⟨hp,hd⟩ := A.adjustment_int h S.B re (p := Z.arg ω) (Z.domain ω)
  have hi : (∫ s in Ioi (0:ℝ), N.srcX 0 s + N.srcY 1 s) =
      ∫ s in Ioi (0:ℝ), (kY θ Z.a (impact (Z.arg ω)) s + KY θ Z.a (impact (Z.arg ω)) s) * (s + S.u (sky ω)) +
        A.adjustment θ S.B re Z.a (Z.arg ω) s :=
    setIntegral_congr_fun measurableSet_Ioi fun _ ht => A.trace_dens S h Z ω (le_of_lt ht)
  rw [integral_add hm hp,he,hd,integral_add (N.srcX_int 0) (N.srcY_int 1),
    show impact (Z.arg ω) = Z.y (sky ω) from rfl] at hi
  change (N.TX 0 + N.TY 1) / 2 = _
  rw [Beam.TX,Beam.TY,hi]
  ring


lemma Tm_im : (plus (A.beam S.toComplete h Z ω).Tm).im =
    Lker θ Z.a (Z.y (sky ω)) * A.sum h θ S.B im Z.a (Z.arg ω) := by
  let N := A.beam S.toComplete h Z ω
  have hd := (A.adjustment_int h S.B im (p := Z.arg ω) (Z.domain ω)).2
  have hi : (∫ s in Ioi (0:ℝ), N.srcY 0 s - N.srcX 1 s) =
      ∫ s in Ioi (0:ℝ), A.adjustment θ S.B im Z.a (Z.arg ω) s :=
    setIntegral_congr_fun measurableSet_Ioi fun _ ht => A.twist_dens S h Z ω (le_of_lt ht)
  rw [hd,integral_sub (N.srcY_int 0) (N.srcX_int 1),
    show impact (Z.arg ω) = Z.y (sky ω) from rfl] at hi
  change (N.TY 0 - N.TX 1) / 2 = _
  rw [Beam.TY,Beam.TX,hi]
  ring

theorem beam_moment :
    (A.beam S.toComplete h Z ω).ζ.re = Lker θ Z.a (Z.y (sky ω)) *
      (divS Z.b ω.1 ω.2 / 2 + S.u (sky ω) - c θ Z.a (Z.y (sky ω)) +
        A.sum h θ S.B re Z.a (Z.arg ω)) ∧
    (A.beam S.toComplete h Z ω).ζ.im = Lker θ Z.a (Z.y (sky ω)) *
      (curlS Z.b ω.1 ω.2 / 2 + A.sum h θ S.B im Z.a (Z.arg ω)) := by
  have hz : (A.beam S.toComplete h Z ω).ζ =
      (Lker θ Z.a (Z.y (sky ω)) : ℂ) * plus (Hadapt Z.b ω.1 ω.2) +
       plus (A.beam S.toComplete h Z ω).Tm - 1 := by
    rw [Beam.ζ,Beam.moment,plus_sub,plus_add,plus_smul,plus_one,A.beam_L]
    rfl
  rw [hz, plus_Hadapt, plus_Hframe]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.one_im,A.Tm_re S h Z ω,A.Tm_im S h Z ω]
  constructor <;> ring




/-- Solvability of the two moment equations, incorporating radiation
all the way along each complete ray. -/
theorem fit (θ : Voltage) : ∃ (Z : Test θ) (ζ : ℂ), A.Matched S.toComplete h Z ζ := by
  obtain ⟨m,hm,F,G,hF,hG⟩ := A.both h θ S.B (mean S.u)
  have hs := exists_solution S.delay S.layered.upos hm F G
  rw [hF,hG] at hs
  obtain ⟨W⟩ := hs
  refine ⟨W.toTest,W.ζ,W.fit,fun ω => ?_⟩
  obtain ⟨hr,hi⟩ := A.beam_moment S h W.toTest ω
  exact Complex.ext (hr.trans (W.divergence ω)) (hi.trans (W.curl ω))

end Radiation

end RN


end

end NullPenrose.ShearedFit
