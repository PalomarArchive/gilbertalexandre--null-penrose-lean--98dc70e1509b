module

public import NullPenrose.ShearedComplete.D2Data

/-!
# Twist, focusing and the area flux at the moving interface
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


namespace D2


namespace Piece

variable (P : Piece) (ω : Angle)

lemma dM (s : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => P.M ω t i j) (P.V ω s i j) s :=
  block_radial (P.frame.of_le (by norm_num)) (axes ω) i j

lemma dV (s : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => P.V ω t i j) (P.N ω s i j) s :=
  block_radial ((radial_smooth (k := 2) P.frame).of_le (by norm_num)) (axes ω) i j

lemma Mc (i j : Fin 2) : Continuous (fun s => P.M ω s i j) :=
  block_cont P.frame.continuous ω i j

lemma Vc (i j : Fin 2) : Continuous (fun s => P.V ω s i j) :=
  block_cont (radial_smooth (k := 2) P.frame).continuous ω i j

lemma Nc (i j : Fin 2) : Continuous (fun s => P.N ω s i j) :=
  block_cont (radial_C1 (radial_smooth (k := 2) P.frame)).continuous ω i j

lemma twist {s : ℝ} (h : P.Constraint ω s) : (pairing (P.M ω s) (P.V ω s)).im = 0 :=
  pairing_symm h.orientation h.parallel

lemma pair_cont : Continuous (fun s => pairing (P.M ω s) (P.V ω s)) :=
  ((cont_plus (P.Mc ω)).star.mul (cont_plus (P.Vc ω))).sub
    ((cont_minus (P.Mc ω)).star.mul (cont_minus (P.Vc ω)))


lemma det_cont : Continuous (fun s => (P.M ω s).det) := by
  simp only [Matrix.det_fin_two]
  exact ((P.Mc ω _ _).mul (P.Mc ω _ _)).sub ((P.Mc ω _ _).mul (P.Mc ω _ _))

lemma focus_cont {s : ℝ} (h : P.Constraint ω s) : ContinuousAt (P.j ω) s := by
  have hc := ((cont_plus (P.Mc ω)).star.mul (cont_plus (P.Nc ω))).sub
    ((cont_minus (P.Mc ω)).star.mul (cont_minus (P.Nc ω)))
  have hp : Continuous (fun t => (pairing (P.M ω t) (P.N ω t)).re) :=
    Complex.continuous_re.comp hc
  apply (hp.neg.continuousAt.div (P.det_cont ω).continuousAt h.orientation.ne').congr
  filter_upwards [(P.det_cont ω).continuousAt.eventually (Ioi_mem_nhds h.orientation)] with t ht
  change -(pairing (P.M ω t) (P.N ω t)).re / (P.M ω t).det = P.j ω t
  rw [pairing_focus _ _ ht,neg_neg,mul_div_cancel_right₀ _ (ne_of_gt ht)]
  rfl

lemma expansion {s : ℝ} (h : P.Constraint ω s) :
    (pairing (P.M ω s) (P.V ω s)).re = (P.M ω s).det * (P.B ω s).trace / 2 := by
  rw [B,Matrix.trace_mul_comm,inverse,Matrix.mul_smul,Matrix.trace,Fin.sum_univ_two]
  simp only [Matrix.diag_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← mul_add,pairing_trace]
  field_simp [h.orientation.ne']

lemma twist_second {s : ℝ} (h : ∀ᶠ t in 𝓝 s, P.Constraint ω t) :
    pairing (P.M ω s) (P.N ω s) = ((-(P.j ω s * (P.M ω s).det) : ℝ) : ℂ) := by
  apply Complex.ext
  · exact pairing_focus _ _ h.self_of_nhds.orientation
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
    (pairing_deriv (P.dM ω s) (P.dV ω s))
  have he := hd.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    (h.mono fun _ ht => P.twist ω ht))
  change (pairing (P.V ω s) (P.V ω s) + pairing (P.M ω s) (P.N ω s)).im = 0 at he
  rw [Complex.add_im,pairing_self,zero_add] at he
  exact he

end Piece


namespace Datum

variable (S : Datum) (ω : Angle)

lemma area_flux :
    pairing (S.inside.M ω (S.T (sky ω))) (S.inside.V ω (S.T (sky ω))) =
      pairing (S.outside.M ω (S.T (sky ω))) (S.outside.V ω (S.T (sky ω))) := by
  have hi := S.lower ω _ ⟨(S.time_pos ω).le,le_rfl⟩
  have ho := S.upper ω _ le_rfl
  apply Complex.ext
  · rw [S.inside.expansion ω hi,S.outside.expansion ω ho,(S.transmission ω).coframe,
      (S.transmission ω).expansion]
  rw [S.inside.twist ω hi,S.outside.twist ω ho]

lemma near {s : ℝ} (hs : 0 < s) (hn : s ≠ S.T (sky ω)) :
    ∀ᶠ t in 𝓝 s, (S.piece ω s).Constraint ω t := by
  filter_upwards [Ioi_mem_nhds hs,S.piece_near hn] with t ht he
  rw [← he]
  exact S.active (le_of_lt ht)

lemma join_cont {E : Type*} [TopologicalSpace E] {F : Piece → ℝ → E}
    (hc : ∀ P, Continuous (F P)) (he : F S.inside (S.T (sky ω)) = F S.outside (S.T (sky ω))) :
    Continuous (fun s => F (S.piece ω s) s) := by
  have h := (hc S.inside).if_le (hc S.outside)
    continuous_id continuous_const (fun s (hs : s = S.T (sky ω)) => hs ▸ he)
  apply h.congr
  intro s
  simp only [piece,atPoint,id_eq]
  split <;> rfl

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
