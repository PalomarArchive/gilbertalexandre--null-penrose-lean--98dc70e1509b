module

public import NullPenrose.ShearedComplete.D3Moments
public import NullPenrose.ShearedComplete.D3Comparison

/-!
# Matching a complete ray to the fitted angular moments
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


namespace Layered

variable (S : Layered) (Z : Test uncharged) (ω : Angle) {s : ℝ}

lemma beam_expansion (hs : 0 ≤ s) :
    (S.toComplete.beam Z ω).M s = (s+S.u (sky ω)) • (1:M2) +
      adj (block (Z.basis ω) (S.atlas.perturbation s (sky ω))) := by
  have hr : Represents (Z.basis ω) (sky ω) (S.atlas.C S.u s (sky ω))
      ((S.toComplete.beam Z ω).M s) := by
    rw [S.toComplete.beam_M]
    exact Turn.represents (Z.angle ω) (S.realize ω s hs)
  have he := congrArg adj hr.matrix
  rw [adj_adj,Layers.C,Residual.C,add_assoc,block_add,block_smul,Test.basis,block_id] at he
  rw [← he]
  simpa only [Test.basis,Layers.perturbation,one_smul] using adj_affine (s+S.u (sky ω)) 1
    (block (Z.basis ω) (S.atlas.perturbation s (sky ω)))

lemma trace_dens (hs : 0 ≤ s) :
    (S.toComplete.beam Z ω).srcX 0 s + (S.toComplete.beam Z ω).srcY 1 s =
      massKernel Z.a (Z.y (sky ω)) s * (s + S.u (sky ω)) +
      Probe.trace.weight Z.a (Z.arg ω) s (S.atlas.perturbation s (sky ω)) := by
  have h : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  rw [Beam.srcX,Beam.srcY,Beam.Ξ,S.toComplete.beam_t,S.beam_expansion Z ω hs,
    Beam.κ,Beam.K,S.toComplete.beam_y,Probe.weight_apply]
  rw [show impact (Z.arg ω) = Z.y (sky ω) from rfl,Z.arg_eq]
  generalize S.atlas.perturbation s (sky ω) = M
  simp only [show (S.toComplete.beam Z ω).θ = uncharged from rfl,
    show (S.toComplete.beam Z ω).a = Z.a from rfl,insertRow,Pi.smul_apply,Pi.zero_apply,
    smul_eq_mul,mul_zero,add_zero,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,
    Probe.trace,LinearMap.coe_mk,AddHom.coe_mk,Screen.tr_eq h,map_smul,
    smul_dotProduct,dotProduct_smul,adj,block,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,massKernel,KY]
  linear_combination -hY uncharged Z.a (Z.y (sky ω)) s *
    (M (Z.basis ω 0) ⬝ᵥ Z.basis ω 0) * Z.d_sq ω

lemma twist_dens (hs : 0 ≤ s) :
    (S.toComplete.beam Z ω).srcY 0 s - (S.toComplete.beam Z ω).srcX 1 s =
      Probe.twist.weight Z.a (Z.arg ω) s (S.atlas.perturbation s (sky ω)) := by
  rw [Beam.srcX,Beam.srcY,Beam.Ξ,S.toComplete.beam_t,S.beam_expansion Z ω hs,
    Beam.κ,Beam.K,S.toComplete.beam_y,Probe.weight_apply]
  rw [show impact (Z.arg ω) = Z.y (sky ω) from rfl,Z.arg_eq]
  generalize S.atlas.perturbation s (sky ω) = M
  simp only [show (S.toComplete.beam Z ω).θ = uncharged from rfl,
    show (S.toComplete.beam Z ω).a = Z.a from rfl,insertRow,Pi.smul_apply,Pi.zero_apply,
    smul_eq_mul,mul_zero,add_zero,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne one_ne_zero,Matrix.one_apply_ne zero_ne_one,
    Probe.twist,LinearMap.coe_mk,AddHom.coe_mk,Z.im_entry,Z.cross_eq,map_smul,
    smul_dotProduct,dotProduct_smul,adj,block,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,KY]
  linear_combination hY uncharged Z.a (Z.y (sky ω)) s *
    (M (Z.basis ω 0) ⬝ᵥ Z.basis ω 1) * Z.d_sq ω



lemma Tm_re : (plus (S.toComplete.beam Z ω).Tm).re =
    1 + Lker uncharged Z.a (Z.y (sky ω)) * (S.u (sky ω) - c uncharged Z.a (Z.y (sky ω))
      + Probe.trace.total S.atlas Z.a (Z.arg ω)) := by
  let N := S.toComplete.beam Z ω
  obtain ⟨hm,he⟩ := (Z.domain ω).massKernel_shift (S.u (sky ω))
  obtain ⟨hp,hd⟩ := Probe.trace.total_int (p := Z.arg ω) S.atlas (Z.domain ω) (nVec_dot_self _ _)
  have hi : (∫ s in Ioi (0:ℝ), N.srcX 0 s + N.srcY 1 s) =
      ∫ s in Ioi (0:ℝ), massKernel Z.a (Z.y (sky ω)) s * (s + S.u (sky ω)) +
        Probe.trace.weight Z.a (Z.arg ω) s (S.atlas.perturbation s (Z.arg ω).1) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ ht => S.trace_dens Z ω (le_of_lt ht)
  rw [integral_add hm hp,he,hd,integral_add (N.srcX_int 0) (N.srcY_int 1),
    show impact (Z.arg ω) = Z.y (sky ω) from rfl] at hi
  change (N.TX 0 + N.TY 1) / 2 = _
  rw [Beam.TX,Beam.TY,hi]
  ring


lemma Tm_im : (plus (S.toComplete.beam Z ω).Tm).im =
    Lker uncharged Z.a (Z.y (sky ω)) * Probe.twist.total S.atlas Z.a (Z.arg ω) := by
  let N := S.toComplete.beam Z ω
  have hd := (Probe.twist.total_int (p := Z.arg ω) S.atlas (Z.domain ω) (nVec_dot_self _ _)).2
  have hi : (∫ s in Ioi (0:ℝ), N.srcY 0 s - N.srcX 1 s) =
      ∫ s in Ioi (0:ℝ), Probe.twist.weight Z.a (Z.arg ω) s
        (S.atlas.perturbation s (Z.arg ω).1) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ ht => S.twist_dens Z ω (le_of_lt ht)
  rw [hd,integral_sub (N.srcY_int 0) (N.srcX_int 1),
    show impact (Z.arg ω) = Z.y (sky ω) from rfl] at hi
  change (N.TY 0 - N.TX 1) / 2 = _
  rw [Beam.TY,Beam.TX,hi]
  ring

theorem beam_moment :
    (S.toComplete.beam Z ω).ζ.re = Lker uncharged Z.a (Z.y (sky ω)) *
      (divS Z.b ω.1 ω.2 / 2 + S.u (sky ω) - c uncharged Z.a (Z.y (sky ω)) +
        Probe.trace.total S.atlas Z.a (Z.arg ω)) ∧
    (S.toComplete.beam Z ω).ζ.im = Lker uncharged Z.a (Z.y (sky ω)) *
      (curlS Z.b ω.1 ω.2 / 2 + Probe.twist.total S.atlas Z.a (Z.arg ω)) := by
  have hz : (S.toComplete.beam Z ω).ζ =
      (Lker uncharged Z.a (Z.y (sky ω)) : ℂ) * plus (Hadapt Z.b ω.1 ω.2) +
       plus (S.toComplete.beam Z ω).Tm - 1 := by
    rw [Beam.ζ,Beam.moment,plus_sub,plus_add,plus_smul,plus_one,S.toComplete.beam_L]
    rfl
  rw [hz, plus_Hadapt, plus_Hframe]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.one_im,S.Tm_re Z ω,S.Tm_im Z ω]
  constructor <;> ring


lemma upos (x : V3) (hx : x ∈ S2) : 0 < S.u x := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [← show (S.X (θ,φ)).u = S.u (nVec θ φ) from S.radius (θ,φ)]
  exact (S.X (θ,φ)).u_pos

/-- Solvability of both moment equations for the complete sheared end
and all the graph corrections, including where the impact vanishes. -/
theorem fit : ∃ (Z : Test uncharged) (ζ : ℂ), S.toComplete.Matched Z ζ := by
  obtain ⟨m, hm, F, G, hF, hG⟩ :=
    Probe.both_admit S.atlas (mean_pos S.delay.continuous S.upos)
  have hs := exists_solution S.delay S.upos hm F G
  rw [hF,hG] at hs
  obtain ⟨W⟩ := hs
  refine ⟨W.toTest,W.ζ,W.fit,fun ω => ?_⟩
  obtain ⟨hr,hi⟩ := S.beam_moment W.toTest ω
  exact Complex.ext (hr.trans (W.divergence ω)) (hi.trans (W.curl ω))

end Layered


theorem D3Smooth.fit (S : D3Smooth) :
    ∃ (Z : Test uncharged) (ζ : ℂ), S.toComplete.Matched Z ζ :=
  S.layered.fit

end RN


end

end NullPenrose.ShearedFit
